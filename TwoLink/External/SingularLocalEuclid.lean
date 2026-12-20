module

public import TwoLink.External.SingularLocalGenerator
public import TwoLink.External.SingularLocalRadial

/-!
# Fundamental classes on small balls and vanishing above the dimension

A fundamental chain on a compact convex body generates the local group
at every point of the body. For vanishing in larger degrees, compact
supports need not be convex. A fixed chain remains a relative cycle on
a neighborhood of the compact set, so finite unions of closed balls suffice.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Metric SphereCharts Topology
open scoped Classical
open Ambient (H)

variable {n : ℕ}

theorem upper_convex {K : Set (Space (n+1))} (hc : Convex ℝ K) (hb : Bornology.IsBounded K) :
    Upper (n+1) K := by
  rcases K.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]; exact upper_empty _
  obtain ⟨e,_⟩ := complement_equiv hc hb hx
  intro m hm a ha
  cases m with
  | zero => omega
  | succ m =>
    have := sphere_above (k := m) (n := n) (by omega)
    have := (induced m (e.trans (punctured_equiv x))).injective.subsingleton
    exact (δ_bounds (⟨a,ha⟩ : Cyc (m+1) K)).mp (Subsingleton.elim _ _)

theorem upper_finite_convex {ι : Type} (s : Finset ι) (A : ι → Set (Space (n+1)))
    (hc : ∀ i, Convex ℝ (A i)) (hk : ∀ i, IsCompact (A i)) :
    Upper (n+1) (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using upper_empty (X := Space (n+1)) (n+1)
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hb : IsCompact (⋃ j ∈ s, A j) :=
      s.finite_toSet.isCompact_biUnion (fun j _ => hk j)
    apply (upper_convex (hc i) (hk i).isBounded).union (ih A hc hk) (hk i).isClosed hb.isClosed
    rw [inter_iUnion₂]
    exact ih (fun j => A i ∩ A j) (fun j => (hc i).inter (hc j))
      (fun j => (hk i).inter_right (hk j).isClosed)

theorem upper_euclidean {K : Set (Space (n+1))} (hk : IsCompact K) : Upper (n+1) K := by
  intro m hm a ha
  obtain ⟨U,hu,hku,h⟩ := cyc_neighborhood ha
  choose r hr hs using fun x : K =>
    nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hku x.property))
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let A (x : K) := closedBall x.val (r x)
  have hsub : K ⊆ ⋃ x ∈ s, A x := hs'.trans (iUnion₂_mono fun _ _ => ball_subset_closedBall)
  have hup := upper_finite_convex s A (fun _ => convex_closedBall _ _)
    (fun _ => isCompact_closedBall _ _)
  exact bdy_mono hsub (hup m hm (cyc_mono (iUnion₂_subset fun x _ => hs x) h))

/-- A common integral generator at all points of a bounded convex set. -/
theorem convex_generator {K : Set (Space (n+2))} (hc : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hne : K.Nonempty) :
    ∃ a : Chain (n+2) (Space (n+2)), a ∈ Cyc (n+2) K ∧ ∀ y ∈ K, Generator {y} a := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨e,_⟩ := complement_equiv hc hb hx
  let u := (induced (n+1) (e.trans (punctured_equiv x))).trans (sphereTop n)
  obtain ⟨z,hz⟩ := δ_surjective (K := K) (u.symm 1)
  refine ⟨z.val,z.property,?_⟩
  intro y hy
  obtain ⟨e',he'⟩ := complement_equiv hc hb hy
  let v := induced (n+1) e'
  let w := v.symm.trans u
  apply Generator.of_boundary (⟨z.val,cyc_mono (singleton_subset_iff.mpr hy) z.property⟩ :
    Cyc (n+2) {y}) w
  rw [δ_mono (singleton_subset_iff.mpr hy),← he']
  change u (v.symm (v (δ (n+1) K z))) = 1
  rw [v.symm_apply_apply,hz,u.apply_symm_apply]

variable {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}

/-- Euclidean neighborhoods, only required at points of the support. -/
def Modeled (n : ℕ) (K : Set X) :=
  ∀ x ∈ K, ∃ f : C(Space n,X), IsOpenEmbedding f ∧ x ∈ range f

theorem Modeled.upper (h : Modeled (n+1) K) (hk : IsCompact K) : Upper (n+1) K := by
  let P (S : Set X) := ∀ A, A ⊆ S → IsCompact A → Upper (n+1) A
  suffices P K from this K Subset.rfl hk
  apply compact_induction hk P
  · intro A ha _
    rw [eq_empty_of_subset_empty ha]
    exact upper_empty _
  · intro A B _ _ ha hb pa pb L hl hk'
    have hu := hk'.inter_right ha.isClosed
    have hv := hk'.inter_right hb.isClosed
    have e : (L ∩ A) ∪ (L ∩ B) = L := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left hl]
    rw [← e]
    exact (pa _ inter_subset_right hu).union (pb _ inter_subset_right hv)
      hu.isClosed hv.isClosed (pa _ (inter_subset_left.trans inter_subset_right)
        (hu.inter_right hv.isClosed))
  intro x hx
  obtain ⟨f,hf,hx⟩ := h x hx
  refine ⟨range f,hf.isOpen_range.mem_nhds hx,?_⟩
  intro L _ hl _ A ha hk'
  apply Upper.of_openEmbedding hf hk'.isClosed (ha.trans hl)
  apply upper_euclidean
  rw [hf.toIsEmbedding.isCompact_iff,image_preimage_eq_of_subset (ha.trans hl)]
  exact hk'

theorem Modeled.generators (h : Modeled (n+2) K) (x : X) (hx : x ∈ K) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ a : Chain (n+2) X, ∀ y ∈ U, Generator {y} a := by
  obtain ⟨f,hf,u,rfl⟩ := h x hx
  obtain ⟨a,_,ha⟩ := convex_generator (convex_closedBall u 1)
    (isCompact_closedBall u 1).isBounded ⟨u,mem_closedBall_self zero_le_one⟩
  refine ⟨_,hf.isOpenMap _ (isOpen_ball (x := u) (ε := 1)),
    ⟨u,mem_ball_self zero_lt_one,rfl⟩,push _ f a,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  apply Generator.of_openEmbedding hf isClosed_singleton (singleton_subset_iff.mpr (mem_range_self y))
  have he : f ⁻¹' {f y} = {y} := Set.ext fun _ => hf.injective.eq_iff
  rw [he]
  exact ha y (ball_subset_closedBall hy)

end TwoLink.Singular.Local
