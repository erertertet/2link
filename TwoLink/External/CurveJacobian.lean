module

public import TwoLink.External.CurveAngle
public import TwoLink.External.CurveOrientation

/-!
# Oriented changes of coordinates along a line

The derivative of a coordinate change fixing the first axis has first
column (1,0). Its convex interpolation with the identity is nonsingular
provided the change preserves orientation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

lemma det_plane (d : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det d.toLinearMap =
      (d (1,0)).1 * (d (0,1)).2 - (d (0,1)).1 * (d (1,0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

lemma plane_local_of_det {k : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ k w)
    (hd : LinearMap.det (fderiv ℝ k z).toLinearMap ≠ 0) :
    IsLocalDiffeomorphAt plane plane ∞ k z := by
  refine local_of_mfderiv rfl (by simp [plane,ModelWithCorners.IsInteriorPoint])
    (by simp [plane,ModelWithCorners.IsInteriorPoint])
    (hs.mono fun _ h => h.contMDiffAt) ?_
  rw [plane,mfderiv_eq_fderiv]
  have hi : Injective (fderiv ℝ k z) :=
    fun _ _ h => (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)).injective
      (by rw [LinearMap.equivOfIsUnitDet_apply,LinearMap.equivOfIsUnitDet_apply];exact h)
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (k z)).symm.injective.comp
    (hi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective)

def axisBlend (β : ℝ × ℝ → ℝ) (h : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :=
  z + β z • (h z - z)

lemma axisBlend_fix {β : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (he : h z = z) :
    axisBlend β h z = z := by simp [axisBlend,he]

lemma fix_fst {h : ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hs : DifferentiableAt ℝ h (t,0)) (he : ∀ᶠ s in 𝓝 t, h (s,0) = (s,0)) :
    fderiv ℝ h (t,0) (1,0) = (1,0) := by
  let d := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hd : HasDerivAt (fun s => (s,(0:ℝ))) (1,0) t := d.hasFDerivAt.hasDerivAt
  exact (hs.hasFDerivAt.comp_hasDerivAt t hd).unique (hd.congr_of_eventuallyEq he)

lemma axisBlend_positive {β : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hb : ContDiff ℝ ∞ β) (hm : β (t,0) ∈ Icc (0:ℝ) 1)
    (hs : ∀ᶠ w in 𝓝 (t,0), ContDiffAt ℝ ∞ h w)
    (hd : 0 < LinearMap.det (fderiv ℝ h (t,0)).toLinearMap)
    (he : ∀ᶠ s in 𝓝 t, h (s,0) = (s,0)) :
    0 < LinearMap.det (fderiv ℝ (axisBlend β h) (t,0)).toLinearMap := by
  have h₁ := hs.self_of_nhds.differentiableAt (by simp)
  have h₂ := hb.differentiable (by simp) (t,0)
  have hi := hasFDerivAt_id (𝕜 := ℝ) (t,(0:ℝ))
  have hder := hi.add (h₂.hasFDerivAt.smul (h₁.hasFDerivAt.sub hi))
  have hfirst := fix_fst h₁ he
  rw [det_plane,hfirst] at hd
  simp only [one_mul,mul_zero,sub_zero] at hd
  change 0 < LinearMap.det (fderiv ℝ (id + β • (h - id)) (t,0)).toLinearMap
  rw [hder.fderiv,det_plane]
  simp [he.self_of_nhds,hfirst]
  have hx := hm.1
  have hy := hm.2
  rcases hx.eq_or_lt with h|h
  · rw [← h];norm_num
  nlinarith [mul_pos h hd]

lemma axisBlend_local {β : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hb : ContDiff ℝ ∞ β) (hm : β (t,0) ∈ Icc (0:ℝ) 1)
    (hs : ∀ᶠ w in 𝓝 (t,0), ContDiffAt ℝ ∞ h w)
    (hd : 0 < LinearMap.det (fderiv ℝ h (t,0)).toLinearMap)
    (he : ∀ᶠ s in 𝓝 t, h (s,0) = (s,0)) :
    IsLocalDiffeomorphAt plane plane ∞ (axisBlend β h) (t,0) := by
  refine plane_local_of_det ?_ (axisBlend_positive hb hm hs hd he).ne'
  filter_upwards [hs] with w hw
  exact contDiffAt_id.add (hb.contDiffAt.smul (hw.sub contDiffAt_id))

end TwoLink.External.Curve
