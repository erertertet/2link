module

public import TwoLink.External.EngulfSweepSheet
public import TwoLink.External.SardAt

/-!
# General position for affine motions with a varying cutoff

The incidence equation determines the translation vector away from
the zero locus of the cutoff. On the zero locus we assume disjointness.
The incidence set is therefore a compact part of a regular fiber.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function Manifold MeasureTheory
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {K : Set X} {S : Set A}

local instance : MeasurableSpace (E 5) := borel _
local instance : BorelSpace (E 5) := ⟨rfl⟩

lemma finite_level {f : A → E 5} {y : E 5}
    (hd : Module.finrank ℝ A ≤ 5) (hc : IsCompact S)
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hr : ∀ x ∈ S, Surjective (fderiv ℝ f x)) (he : ∀ x ∈ S, f x = y) :
    S.Finite ∧ (Module.finrank ℝ A < 5 → S = ∅) := by
  have hm (x : A) (hx : x ∈ S) : Module.finrank ℝ A = Module.finrank ℝ (E 5) := by
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ f x).toLinearMap) (hr x hx)
    rw [finrank_euclideanSpace_fin] at h ⊢
    exact le_antisymm hd h
  constructor
  · apply hc.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    let L := (fderiv ℝ f x).toLinearMap
    have hb : Bijective L := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (hm x hx)).mpr (hr x hx),hr x hx⟩
    let T := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
    have hf : HasFDerivAt f T.toContinuousLinearMap x :=
      ((hs x hx).differentiableAt (by simp)).hasFDerivAt
    let e := (hs x hx).toOpenPartialHomeomorph f hf (by simp)
    have ho : x ∈ e.source := (hs x hx).mem_toOpenPartialHomeomorph_source hf (by simp)
    refine ⟨_,e.open_source,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ho,hx⟩)⟩
    exact fun z hz => e.injOn hz.1 ho ((he z hz.2).trans (he _ hx).symm)
  · intro hl
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := hm x hx
    rw [finrank_euclideanSpace_fin] at h
    exact hl.ne h

def incidence (e : Cell X) (K : Set X) (S : Set A) (u : A → E 5) (t : A → ℝ)
    (y : E 5) := {x ∈ S | e.map (u x + t x • y) ∈ K}

lemma ae_piece (e : Cell X) (hd : Module.finrank ℝ A ≤ 3)
    (hc : IsCompact S) {u : A → E 5} {t : A → ℝ}
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) (ht : ∀ x ∈ S, ContDiffAt ℝ ∞ t x)
    {k : E 2 → X} {L : Set (E 2)} (hl : IsCompact L)
    (hk : ∀ z ∈ L, ContMDiffAt (𝓡 2) (𝓡 5) ∞ k z)
    (h0 : ∀ x ∈ S, t x = 0 → e.map (u x) ∉ k '' L) :
    ∀ᵐ y : E 5 ∂Measure.addHaar, (incidence e (k '' L) S u t y).Finite ∧
      (Module.finrank ℝ A < 3 → incidence e (k '' L) S u t y = ∅) := by
  let D := {z ∈ S ×ˢ L | t z.1 ≠ 0 ∧ k z.2 ∈ range e.map}
  let f := fun z : A × E 2 => (t z.1)⁻¹ • (e.inv (k z.2) - u z.1)
  have hf (z) (hz : z ∈ D) : ContDiffAt ℝ ∞ f z := by
    have hi := contMDiffAt_iff_contDiffAt.mp ((e.inv_diff hz.2.2).1.comp _ (hk _ hz.1.2))
    exact (((ht _ hz.1.1).comp z contDiffAt_fst).inv hz.2.1).smul
      ((hi.comp z contDiffAt_snd).sub ((hu _ hz.1.1).comp z contDiffAt_fst))
  filter_upwards [Sard.ae_regular_at Measure.addHaar hf] with y hy
  let g (z : A × E 2) := e.map (u z.1 + t z.1 • y)
  let P := {z ∈ S ×ˢ L | g z = k z.2}
  have hP : IsCompact P := by
    refine (hc.prod hl).of_isClosed_subset ?_ (fun _ hz => hz.1)
    apply (hc.prod hl).isClosed.isClosed_eq
    · exact fun z hz => (e.continuous.continuousAt.comp
        (((hu _ hz.1).continuousAt.comp continuousAt_fst).add
          (((ht _ hz.1).continuousAt.comp continuousAt_fst).smul continuousAt_const))).continuousWithinAt
    · exact fun z hz => ((hk _ hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt
  have hs : P ⊆ D := by
    intro z hz
    refine ⟨hz.1,?_,⟨_,hz.2⟩⟩
    intro h
    have hh := hz.2
    unfold g at hh
    rw [h,zero_smul,add_zero] at hh
    exact h0 _ hz.1.1 h ⟨_,hz.1.2,hh.symm⟩
  have he (z) (hz : z ∈ P) : f z = y := by
    unfold f
    rw [← hz.2]
    unfold g
    rw [e.left,add_sub_cancel_left,inv_smul_smul₀ (hs hz).2.1]
  have hd' : Module.finrank ℝ (A × E 2) = Module.finrank ℝ A + 2 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin]
  obtain ⟨hfin,hem⟩ := finite_level (f := f) (by omega) hP (fun _ h => hf _ (hs h))
    (fun _ h => hy _ (hs h) (he _ h)) he
  have heq : incidence e (k '' L) S u t y = Prod.fst '' P := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,h⟩
      exact ⟨(x,z),⟨⟨hx,hz⟩,h.symm⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨⟨hx,hz⟩,h⟩,rfl⟩
      exact ⟨hx,z,hz,h.symm⟩
  rw [heq]
  exact ⟨hfin.image _,fun hl => by rw [hem (by omega),image_empty]⟩

theorem ae_incidence (e : Cell X) (hd : Module.finrank ℝ A ≤ 3)
    (hc : IsCompact S) {u : A → E 5} {t : A → ℝ}
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) (ht : ∀ x ∈ S, ContDiffAt ℝ ∞ t x)
    (hk : Thin K) (h0 : ∀ x ∈ S, t x = 0 → e.map (u x) ∉ K) :
    ∀ᵐ y : E 5 ∂Measure.addHaar, (incidence e K S u t y).Finite ∧
      (Module.finrank ℝ A < 3 → incidence e K S u t y = ∅) := by
  obtain ⟨ι,_,k,L,h,rfl⟩ := hk
  have h₁ := ae_all_iff.mpr fun i => ae_piece e hd hc hu ht (h i).1 (h i).2
    (fun x hx h' he => h0 _ hx h' (mem_iUnion.mpr ⟨i,he⟩))
  filter_upwards [h₁] with y hy
  have he : incidence e (⋃ i, k i '' L i) S u t y =
      ⋃ i, incidence e (k i '' L i) S u t y := by
    ext x
    simp only [incidence,mem_ofPred_eq,mem_iUnion,exists_and_left]
  rw [he]
  exact ⟨finite_iUnion fun i => (hy i).1,fun hl => by simp [fun i => (hy i).2 hl]⟩


variable {p : ℕ} {B : Set (E p)} {u q : E p → E 5}

theorem ae_few (e : Cell X) (H : Height p) (hp : p = 1 ∨ p = 2)
    (hb : IsCompact B) (hu : ∀ x ∈ B, ContDiffAt ℝ ∞ u x)
    (hq : ∀ x ∈ B, ContDiffAt ℝ ∞ q x) (hk : Thin K)
    (h0 : ∀ x ∈ B, x ∈ tsupport H.h → e.map (u x) ∉ K) :
    ∀ᵐ y : E 5 ∂Measure.addHaar, Few (Hits e K B H.h (affine u (fun x => y - q x))) := by
  let D := (B ∩ tsupport H.h) ×ˢ Icc (0:ℝ) 1
  let g (z : E p × ℝ) := u z.1 - z.2 • q z.1
  have hc : IsCompact D := (hb.inter_right (isClosed_tsupport _)).prod isCompact_Icc
  have hd : Module.finrank ℝ (E p × ℝ) = p+1 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
  have hg (z) (hz : z ∈ D) : ContDiffAt ℝ ∞ g z :=
    ((hu _ hz.1.1).comp z contDiffAt_fst).sub
      (contDiffAt_snd.smul ((hq _ hz.1.1).comp z contDiffAt_fst))
  have hz (z) (hz : z ∈ D) (he : z.2 = 0) : e.map (g z) ∉ K := by
    rw [show g z = u z.1 by simp [g,he]]
    exact h0 _ hz.1.1 hz.1.2
  filter_upwards [ae_incidence e (by omega) hc hg (fun _ _ => contDiffAt_snd) hk hz] with y hy
  apply Few.mono (S := Prod.fst '' incidence e K D g Prod.snd y)
  · exact ⟨hy.1.image _,fun hh => by rw [hy.2 (by omega),image_empty]⟩
  rintro x ⟨hx,hh,t,ht,he⟩
  have hs := subset_tsupport H.h (mem_support.mpr hh.ne')
  refine ⟨(x,t),⟨⟨⟨hx,hs⟩,ht.1,ht.2.trans (H.bound x).2⟩,?_⟩,rfl⟩
  change e.map (u x - t • q x + t • y) ∈ K
  change e.map (u x + t • (y - q x)) ∈ K at he
  rw [smul_sub,← add_sub_assoc,add_sub_right_comm] at he
  exact he

theorem ae_miss (e : Cell X) (H : Height p) (hp : p = 1 ∨ p = 2)
    (hb : IsCompact B) (hu : ∀ x ∈ B, ContDiffAt ℝ ∞ u x)
    (hk : Thin K) (h0 : ∀ x ∈ B, x ∈ tsupport H.h → H.h x = 0 → e.map (u x) ∉ K) :
    ∀ᵐ y : E 5 ∂Measure.addHaar, ∀ x ∈ B, x ∈ tsupport H.h →
      e.map (u x + H.h x • y) ∉ K := by
  have hd : Module.finrank ℝ (E p) < 3 := by rw [finrank_euclideanSpace_fin]; omega
  filter_upwards [ae_incidence e hd.le (hb.inter_right (isClosed_tsupport H.h))
    (fun _ hx => hu _ hx.1) (fun _ _ => H.smooth.contDiffAt) hk
    (fun _ hx => h0 _ hx.1 hx.2)] with y hy x hx hs h
  exact notMem_empty x ((hy.2 hd) ▸ (show x ∈ incidence e K (B ∩ tsupport H.h) u H.h y
    from ⟨⟨hx,hs⟩,h⟩))

theorem often_of_ae {P : E 5 → Prop} (h : ∀ᵐ y ∂Measure.addHaar, P y) (x : E 5) :
    ∃ᶠ y in 𝓝 x, P y := mem_closure_iff_frequently.mp (Sard.dense_of_ae h x)

end TwoLink.External.Engulf.Sweep
