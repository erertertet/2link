module

public import TwoLink.External.LevelFrame

/-!
# Continuity and nonvanishing of the stable Jacobian

Express the tangent frame and the differential in a single ambient
chart. The chart matrices cancel, leaving an intrinsic Jacobian with
locally constant sign.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LevelFrame.Block

open Function Set Filter Topology Manifold FrameTube NormalForm
open scoped ContDiff Topology Manifold

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  [TopologicalSpace Y] [ChartedSpace (E 5) Y] {k : ℕ}
  [IsManifold (𝓡 5) ∞ Y] (B : Block X Y k)
  {f : Plane → X} {z : Plane} {p : Y}

def matrixAt (p : Y) (x : X) : E (5+k) →L[ℝ] (E 5 × E k) :=
  (stabilizedCoord k p (B.e ((x,0),0))).comp (B.frame.basis x).toContinuousLinearMap

lemma invertible {x : X} (hp : B.e ((x,0),0) ∈ (chart p).source) :
    (B.matrixAt p x).IsInvertible := by
  have h : Bijective (B.matrixAt p x) := (stable_bijective k hp).comp (B.frame.basis x).bijective
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),rfl⟩

lemma representation (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z)
    (hp : B.map f (point z) ∈ (chart p).source) :
    B.matrix f z = (flatten k).toContinuousLinearMap.comp ((B.matrixAt p (f z)).inverse.comp
      ((fderiv ℝ (chart p ∘ B.map f) (point z)).prodMap (ContinuousLinearMap.id ℝ (E k)))) := by
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (B.map f (point z)) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp)
  have he (v : Domain) :
      fderiv ℝ (chart p ∘ B.map f) (point z) v =
      coord p (B.map f (point z)) (B.differential f z v) := by
    have hh := mvfderiv_comp_apply (point z) (hc.mdifferentiableAt (by simp))
      ((B.regular_map hf).mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (point z)).symm v)
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh
  apply ContinuousLinearMap.ext
  rintro ⟨v,w⟩
  apply congrArg (flatten k)
  symm
  apply (B.invertible (x := f z) hp).inverse_apply_eq.mpr
  symm
  change stabilizedCoord k p _ (B.frame.basis (f z) ((B.frame.basis (f z)).symm
    (B.differential f z v,w))) = (fderiv ℝ (chart p ∘ B.map f) (point z) v,w)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (he v).symm rfl

lemma smooth (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) :
    ContDiffAt ℝ ∞ (B.matrix f) z := by
  let p := B.map f (point z)
  have hp : B.map f (point z) ∈ (chart p).source := mem_chart_source _ _
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (B.map f (point z)) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp)
  have hm := (B.regular_map hf).contMDiffAt
  have hs : ContDiffAt ℝ ∞ (chart p ∘ B.map f) (point z) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp _ hm)
  have hu : ContDiffAt ℝ ∞ (fun y => B.matrixAt p (f y)) z :=
    contMDiffAt_iff_contDiffAt.mp ((B.frame.smooth p (f z) hp).comp z hf.contMDiffAt)
  have hi := (B.invertible (x := f z) hp).contDiffAt_map_inverse.comp z hu
  have ha : ContDiff ℝ ∞ point := by unfold point;fun_prop
  have hd := (hs.fderiv_right (m := ∞) (by simp)).comp z ha.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun y => (flatten k).toContinuousLinearMap.comp
      ((B.matrixAt p (f y)).inverse.comp
      ((fderiv ℝ (chart p ∘ B.map f) (point y)).prodMap (ContinuousLinearMap.id ℝ (E k))))) z :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_const
      (c := (flatten k).toContinuousLinearMap)).clm_comp
      (hi.contMDiffAt.clm_comp (hd.contMDiffAt.clm_prodMap contMDiffAt_const)))
  apply ht.congr_of_eventuallyEq
  filter_upwards [eventually_local hf,(hm.continuousAt.comp (x := z)
    ha.continuous.continuousAt) ((chart p).open_source.mem_nhds hp)] with w hw h'
  exact B.representation hw h'

lemma sign (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) :
    ∀ᶠ w in 𝓝 z, 0 < B.jac f w ↔ 0 < B.jac f z := by
  have hc : ContinuousAt (B.jac f) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (B.smooth hf).continuousAt
  rcases lt_or_gt_of_ne (B.jac_ne hf) with hn|hp
  · filter_upwards [hc (gt_mem_nhds hn)] with w hw
    exact iff_of_false (not_lt.mpr (le_of_lt hw)) hn.not_gt
  filter_upwards [hc (lt_mem_nhds hp)] with w hw
  exact iff_of_true hw hp

end TwoLink.External.LevelFrame.Block
