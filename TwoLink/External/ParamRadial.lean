module

public import TwoLink.External.FibreMarked
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending the projective action of a linear isomorphism

We use a constant positive dilation near the origin, then increase
the dilation on each ray until its image has precisely the original
radius. The radial derivative stays positive during the transition.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube Real
open scoped ContDiff Topology Manifold

abbrev Linear := E 3 ≃L[ℝ] E 3

variable (A : Linear)

def base : ℝ := (‖A.toContinuousLinearMap‖ + 1)⁻¹

lemma base_pos : 0 < base A := inv_pos.mpr (by positivity)

def ratio (x : E 3) := ‖x‖ / ‖A x‖

lemma ne {x : E 3} (hx : x ≠ 0) : A x ≠ 0 := (map_ne_zero_iff A A.injective).mpr hx

lemma base_le {x : E 3} (hx : x ≠ 0) : base A ≤ ratio A x := by
  rw [ratio,le_div_iff₀ (norm_pos_iff.mpr (ne A hx)),base,inv_mul_le_iff₀ (by positivity)]
  have h : ‖A x‖ ≤ ‖A.toContinuousLinearMap‖ * ‖x‖ := A.toContinuousLinearMap.le_opNorm x
  linarith [norm_nonneg x]

def scale (x : E 3) := base A + smoothTransition (4*‖x‖-1) * (ratio A x - base A)

lemma near {x : E 3} (hx : ‖x‖ ≤ 1/4) : scale A x = base A := by
  rw [scale,smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]

lemma far {x : E 3} (hx : 1/2 ≤ ‖x‖) : scale A x = ratio A x := by
  rw [scale,smoothTransition.one_of_one_le (by linarith),one_mul,add_sub_cancel]

lemma scale_pos (x : E 3) : 0 < scale A x := by
  by_cases hx : x = 0
  · subst x
    rw [near A (by simp)]
    exact base_pos A
  exact add_pos_of_pos_of_nonneg (base_pos A)
    (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr (base_le A hx)))

lemma scale_le {x : E 3} (hx : x ≠ 0) : scale A x ≤ ratio A x := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (base_le A hx))
    (smoothTransition.le_one (4*‖x‖-1))
  unfold scale
  linarith

lemma scale_smooth : ContDiff ℝ ∞ (scale A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := base A)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt
      (gt_mem_nhds (by norm_num : ‖(0:E 3)‖ < 1/4))] with y hy
    exact near A (le_of_lt hy)
  have hn : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hx
  have ha : ContDiffAt ℝ ∞ (fun y => ‖A y‖) x :=
    (contDiffAt_norm ℝ (ne A hx)).comp x A.contDiff.contDiffAt
  exact contDiffAt_const.add ((smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul
      ((hn.div ha (norm_ne_zero_iff.mpr (ne A hx))).sub contDiffAt_const))

def along (x : E 3) (r : ℝ) :=
  base A + smoothTransition (4*(r*‖x‖)-1) * (ratio A x - base A)

lemma along_pos (x : E 3) {r : ℝ} (hr : 0 < r) : along A x r = scale A (r • x) := by
  have h : ratio A (r • x) = ratio A x := by
    rw [ratio,map_smul,norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hr.ne')]
    rfl
  rw [scale,h,norm_smul,Real.norm_eq_abs,abs_of_pos hr,along]

lemma along_mono {x : E 3} (hx : x ≠ 0) : Monotone (along A x) := by
  intro r t h
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (smoothTransition.monotone (by nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg x)] :
      4*(r*‖x‖)-1 ≤ 4*(t*‖x‖)-1)) (sub_nonneg.mpr (base_le A hx))) _

lemma scale_mono (x : E 3) {r : ℝ} (hr : 1 ≤ r) : scale A x ≤ scale A (r • x) := by
  by_cases hx : x = 0
  · simp [hx]
  have h := along_mono A hx hr
  rw [along_pos A x (by norm_num : (0:ℝ) < 1),one_smul,
    along_pos A x (zero_lt_one.trans_le hr)] at h
  exact h

lemma scale_deriv (x : E 3) : 0 ≤ fderiv ℝ (scale A) x x := by
  by_cases hx : x = 0
  · simp [hx]
  have h : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hd : HasDerivAt (along A x) (fderiv ℝ (scale A) x x) 1 := by
    have hg : HasDerivAt (fun t : ℝ => scale A (t • x)) (fderiv ℝ (scale A) x x) 1 := by
      have h' := ((scale_smooth A).differentiable (by simp) ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 1 h
      rw [one_smul] at h'
      exact h'
    apply hg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact along_pos A x ht
  exact hd.deriv ▸ (along_mono A hx).deriv_nonneg

end TwoLink.External.Param
