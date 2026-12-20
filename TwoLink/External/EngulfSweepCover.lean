module

public import TwoLink.External.EngulfSweepMove
public import TwoLink.External.EngulfBall
public import TwoLink.External.RelativeSmooth

/-!
# A transverse straight strip near an immersed plate

At a point of an immersed plate choose a direction outside the image of
the derivative. The straight strip over this point is embedded and has
injective derivative. Stability gives a common patch for the whole strip.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Function Filter Manifold
open scoped ContDiff Manifold

variable {p : ℕ} {x : E p}

lemma transverse_strip (hp : p = 1 ∨ p = 2) {u : E p → E 5}
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z) (hi : Injective (fderiv ℝ u x)) :
    ∃ y : E 5, Regular (affine u (fun _ => y)) (wide {x}) := by
  let A := fderiv ℝ u x
  have hn : ¬Surjective A := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) h
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at he
    omega
  unfold Surjective at hn
  push Not at hn
  obtain ⟨y,hy⟩ := hn
  have hy₀ : y ≠ 0 := fun h => hy 0 ((map_zero A).trans h.symm)
  refine ⟨y,?_,?_⟩
  · rintro ⟨z,s⟩ ⟨hz,_⟩ ⟨w,t⟩ ⟨hw,_⟩ he
    change z = x at hz
    change w = x at hw
    subst z w
    have ht : s • y = t • y := add_left_cancel he
    exact Prod.ext rfl (smul_left_injective ℝ hy₀ ht)
  rintro ⟨z,t⟩ ⟨hz,_⟩
  change z = x at hz
  subst z
  refine ⟨?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually hs] with q hq
    exact (hq.comp q contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  let B := ContinuousLinearMap.fst ℝ (E p) ℝ
  let C := ContinuousLinearMap.snd ℝ (E p) ℝ
  have h₁ : HasFDerivAt u A (B (x,t)) := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (affine u (fun _ => y)) (A.comp B + C.smulRight y) (x,t) :=
    (h₁.comp (x,t) B.hasFDerivAt).add (C.smulRight y).hasFDerivAt
  rw [hd.fderiv,injective_iff_map_eq_zero]
  intro w h
  change A w.1 + w.2 • y = 0 at h
  have ht : w.2 = 0 := by
    by_contra he
    apply hy ((-w.2⁻¹) • w.1)
    rw [map_smul,eq_neg_of_add_eq_zero_left h,neg_smul,smul_neg,inv_smul_smul₀ he,neg_neg]
  rw [ht,zero_smul,add_zero] at h
  exact Prod.ext (hi (h.trans (map_zero A).symm)) ht

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [IsManifold (𝓡 5) ∞ X]

theorem movePatch_at (hp : p = 1 ∨ p = 2) {f : E p → X}
    (hs : ContMDiff (𝓡 p) (𝓡 5) ∞ f)
    (hi : ∀ z ∈ box p, Injective (mfderiv (𝓡 p) (𝓡 5) f z))
    (hx : x ∈ interior (box p)) :
    ∃ (P : MovePatch X p) (y : E 5) (b : Height p),
      (∀ z ∈ P.B, f z ∈ range P.e.map) ∧
      Regular (affine (P.e.inv ∘ f) (fun _ => y)) (wide P.B) ∧
      (∀ z, b.h z ≠ 0 → P.H.h z = 1) ∧ (∀ᶠ z in 𝓝 x, b.h z = 1) := by
  obtain ⟨e,he⟩ := exists_cell (f x)
  have hr : f x ∈ range e.map := ⟨0,he⟩
  have hu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (e.inv ∘ f) z := by
    filter_upwards [(e.open_range.preimage hs.continuous).mem_nhds hr] with z hz
    exact contMDiffAt_iff_contDiffAt.mp ((e.inv_diff hz).1.comp z (hs z))
  have hd : Injective (fderiv ℝ (e.inv ∘ f) x) := by
    apply Uncap.injective_of_immersion
    exact (e.inv_diff hr).2.comp
      (IsDiffImmersionAt.of_injective_of_finiteDimensional (hi x (interior_subset hx)))
  obtain ⟨y,hy⟩ := transverse_strip hp hu hd
  obtain ⟨U,ho,hw,hr'⟩ := hy.nearby (isCompact_singleton.prod isCompact_Icc)
  obtain ⟨S,T,hS,_,hxS,hT,hST⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc ho hw
  obtain ⟨B,hB,hxi,hb⟩ := exists_compact_between (isCompact_singleton (x := x))
    ((hS.inter isOpen_interior).inter (e.open_range.preimage hs.continuous))
    (singleton_subset_iff.mpr ⟨⟨hxS rfl,hx⟩,hr⟩)
  obtain ⟨C,a,hC,hc,ha,hi₁,h₀,h₁⟩ := RelativeSmooth.cutoff
    isCompact_singleton isOpen_interior hxi
  obtain ⟨D,b,_,hd',hb',hb₁,hb₀,hb₂⟩ := RelativeSmooth.cutoff
    isCompact_singleton isOpen_interior hi₁
  have hts : tsupport a ⊆ interior B :=
    (closure_minimal (show support a ⊆ C from fun z hz => not_not.mp
      fun h => hz (h₀ z h)) hC.isClosed).trans hc
  refine ⟨⟨B,hB,fun _ h => (hb h).1.2,⟨a,ha,h₁⟩,hts,e⟩,y,⟨b,hb',hb₂⟩,
    fun _ h => (hb h).2,hr'.mono ?_,?_,mem_interior_iff_mem_nhds.mp (hb₁ rfl)⟩
  · exact fun _ h => hST ⟨(hb h.1).1.1,hT h.2⟩
  · exact fun z hz => interior_subset (hd' (not_not.mp fun h => hz (hb₀ z h)))

end TwoLink.External.Engulf.Sweep
