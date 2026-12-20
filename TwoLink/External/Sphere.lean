module

public import TwoLink.Reduction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Subpath

/-!
# Simple connectivity from two charts

Subdivide a path by an arbitrary open cover. For a cover by two simply
connected sets, paths from an anchor in the overlap can be chosen inside
both charts whenever the endpoint is in the overlap. Transport along every
small path preserves the chosen path classes.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X : Type} [TopologicalSpace X]

/-- Induction on homotopy classes of paths by subdivision. -/
theorem path_induction {ι : Type} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ x y : X, Path.Homotopic.Quotient x y → Prop)
    (localPath : ∀ i x y (p : Path x y), Set.range p ⊆ U i → P x y (pathClass p))
    (comp : ∀ x y z p q, P x y p → P y z q → P x z (p.trans q))
    {a b : X} (p : Path a b) : P a b (pathClass p) := by
  obtain ⟨t,h₀,hm,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p ⁻¹' U i) (fun i => (ho i).preimage p.continuous)
    (fun t _ => Set.mem_iUnion.mpr (hc (p t)))
  have part (k : ℕ) : P _ _ (pathClass (p.subpath 0 (t k))) := by
    induction k with
    | zero =>
      rw [h₀,Path.subpath_self]
      obtain ⟨i,hi⟩ := hc (p 0)
      exact localPath i _ _ _ (by simpa using hi)
    | succ k ih =>
      obtain ⟨i,hi⟩ := hs k
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t k)]
      refine comp _ _ _ _ _ ih (localPath i _ _ _ ?_)
      rw [Path.range_subpath_of_le p _ _ (hm (Nat.le_succ k))]
      exact Set.image_subset_iff.mpr hi
  have last := part n
  rw [hn n le_rfl,Path.subpath_zero_one] at last
  have undo {x y : X} (hx : x = a) (hy : y = b)
      (h : P x y (pathClass (p.cast hx hy))) : P a b (pathClass p) := by
    subst x y
    exact h
  exact undo p.source p.target last

theorem paths_in_chart {U : Set X} (hu : IsSimplyConnected U) {a b : X}
    (p q : Path a b) (hp : Set.range p ⊆ U) (hq : Set.range q ⊆ U) : pathClass p = pathClass q := by
  have ha : a ∈ U := hp ⟨0,p.source⟩
  have hb : b ∈ U := hp ⟨1,p.target⟩
  let lift (r : Path a b) (hr : Set.range r ⊆ U) : Path (⟨a,ha⟩ : U) ⟨b,hb⟩ :=
    ⟨⟨fun t => ⟨r t,hr ⟨t,rfl⟩⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source,Subtype.ext r.target⟩
  let := hu.simplyConnectedSpace
  exact Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
    (lift p hp) (lift q hq)).map ⟨Subtype.val, continuous_subtypeVal⟩)

private theorem transport {U : Set X} (hu : IsSimplyConnected U) {a x y : X}
    (p : Path a x) (q : Path a y) (r : Path x y)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (hr : Set.range r ⊆ U) :
    (pathClass p).trans (pathClass r) = pathClass q := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine paths_in_chart hu _ _ ?_ (Set.range_subset_iff.mpr hq)
  rw [Path.trans_range]
  exact Set.union_subset (Set.range_subset_iff.mpr hp) hr

theorem simplyConnected_of_two_sets {U V : Set X} (ou : IsOpen U) (ov : IsOpen V)
    (hu : IsSimplyConnected U) (hv : IsSimplyConnected V)
    (hw : IsPathConnected (U ∩ V)) (cover : U ∪ V = Set.univ) :
    SimplyConnectedSpace X := by
  have pc : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr
    (cover ▸ hu.isPathConnected.union hv.isPathConnected hw.nonempty)
  obtain ⟨a,ha,hb⟩ := hw.nonempty
  have paths (x : X) : ∃ r : Path a x, (x ∈ U → ∀ t, r t ∈ U) ∧ (x ∈ V → ∀ t, r t ∈ V) := by
    by_cases h : x ∈ U
    · by_cases k : x ∈ V
      · obtain ⟨p,hp⟩ := hw.joinedIn _ ⟨ha,hb⟩ _ ⟨h,k⟩
        exact ⟨p,fun _ t => (hp t).1,fun _ t => (hp t).2⟩
      obtain ⟨p,hp⟩ := hu.isPathConnected.joinedIn _ ha _ h
      exact ⟨p,fun _ => hp,fun k' => (k k').elim⟩
    have hx : x ∈ U ∪ V := cover.symm ▸ Set.mem_univ x
    obtain ⟨p,hp⟩ := hv.isPathConnected.joinedIn _ hb _ (hx.resolve_left h)
    exact ⟨p,fun h' => (h h').elim,fun _ => hp⟩
  choose r hr using paths
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨pc,fun x p => ?_⟩
  have key : (pathClass (r x)).trans (pathClass p) = pathClass (r x) := by
    apply path_induction (fun b : Bool => if b then U else V)
      (by intro i; split <;> assumption) ?_
      (fun x y c => (pathClass (r x)).trans c = pathClass (r y)) ?_ ?_ p
    · intro y
      have hy : y ∈ U ∪ V := cover.symm ▸ Set.mem_univ y
      exact hy.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    · intro i y z q h
      cases i
      · exact transport hv _ _ q ((hr y).2 (h ⟨0,q.source⟩)) ((hr z).2 (h ⟨1,q.target⟩)) h
      · exact transport hu _ _ q ((hr y).1 (h ⟨0,q.source⟩)) ((hr z).1 (h ⟨1,q.target⟩)) h
    · intro y z w c d hc hd
      rw [← Path.Homotopic.Quotient.trans_assoc,hc,hd]
  have he := congrArg (pathClass (r x)).symm.trans key
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at he
  exact Path.Homotopic.Quotient.eq.mp he

/-- Stereographic projection identifies the punctured sphere with Euclidean space. -/
theorem sphereChart {n : ℕ} (a : Sphere n) : IsSimplyConnected ({a}ᶜ : Set (Sphere n)) := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := (stereographic' n a).toHomeomorphSourceTarget
  rw [stereographic'_source,stereographic'_target] at e
  exact (e.trans (Homeomorph.Set.univ _)).toHomotopyEquiv.simplyConnectedSpace

/-- The intersection of two punctured sphere charts is path connected. -/
theorem chart_overlap {n : ℕ} (hn : 2 ≤ n) {a b : Sphere n} (hab : a ≠ b) :
    IsPathConnected ({a}ᶜ ∩ {b}ᶜ : Set (Sphere n)) := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' n a
  have allE (x : E n) : x ∈ e.target := by simp [e]
  have hb : b ∈ e.source := by simpa [e] using hab.symm
  have hr : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_cast
  have he : e.symm '' {e b}ᶜ = ({a}ᶜ ∩ {b}ᶜ : Set (Sphere n)) := by
    rw [← stereographic'_source (n := n) a]
    change e.symm '' {e b}ᶜ = e.source ∩ {b}ᶜ
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_target (allE y),fun h => hy
        ((e.right_inv (allE y)).symm.trans (congrArg e (Set.eq_of_mem_singleton h)))⟩
    · rintro ⟨hx,h⟩
      exact ⟨e x,fun h' => h (e.injOn hx hb (Set.eq_of_mem_singleton h')),e.left_inv hx⟩
  rw [← he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hr _).image'
    (e.continuousOn_symm.mono fun y _ => allE y)

/-- In particular, the sphere in the slicing problem is simply connected. -/
theorem simplyConnected_sphere {n : ℕ} (hn : 2 ≤ n) : SimplyConnectedSpace (Sphere n) := by
  obtain ⟨a,ha⟩ := (isPathConnected_sphere (E := E (n+1)) (by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_cast
    omega) 0 (r := 1) (by norm_num)).nonempty
  let v : Sphere n := ⟨a,ha⟩
  have hv := ne_neg_of_mem_unit_sphere ℝ v
  refine simplyConnected_of_two_sets isOpen_compl_singleton isOpen_compl_singleton
    (sphereChart v) (sphereChart (-v)) (chart_overlap hn hv) ?_
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x = v
  · exact Or.inr (h.symm ▸ hv : x ≠ -v)
  exact Or.inl h

end TwoLink.External
