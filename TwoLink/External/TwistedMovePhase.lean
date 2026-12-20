module

public import TwoLink.External.CurveTwist
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Phase correction for the passage through the twisted solid torus

The numerator agrees with the ordinary polar direction near the origin
and becomes constant in the vertical coordinate near the top and bottom.
After cancellation the polar correction is smooth through the origin.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Twisted

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

def ray (z : ℂ) : Circle := Circle.exp z.arg

lemma ray_mul (z : ℂ) : (‖z‖ : ℂ) * ↑(ray z) = z := by
  rw [ray,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]

lemma ray_coe {z : ℂ} (hz : z ≠ 0) : (ray z : ℂ) = z / ‖z‖ :=
  (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
    ((mul_comm _ _).trans (ray_mul _))

lemma ray_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun u => (ray u : ℂ)) z := by
  have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ↑‖u‖ : ℂ → ℂ) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_id.norm ℂ hz)
  have hd : ContDiffAt ℝ ∞ (fun u : ℂ => u / ↑‖u‖) z :=
    by
      simp only [div_eq_mul_inv]
      exact contDiffAt_id.mul (hn.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
  exact hd.congr_of_eventuallyEq
    ((eventually_ne_nhds hz).mono (fun _ h => ray_coe h))

def bump (r : ℝ) := smoothTransition (2-2*r^2)
def clamp (t : ℝ) :=
  t + (1-t)*smoothTransition (2*t-1) + (-1-t)*smoothTransition (-2*t-1)

lemma bump_smooth : ContDiff ℝ ∞ bump := by unfold bump;fun_prop
lemma clamp_smooth : ContDiff ℝ ∞ clamp := by unfold clamp;fun_prop

lemma bump_near {r : ℝ} (hr : |r| ≤ 1/2) : bump r = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  exact smoothTransition.one_of_one_le (by nlinarith)

lemma bump_far {r : ℝ} (hr : 1 ≤ |r|) : bump r = 0 := by
  apply smoothTransition.zero_of_nonpos
  rcases le_abs.mp hr with h|h <;> nlinarith

lemma clamp_near {t : ℝ} (ht : |t| ≤ 1/2) : clamp t = t := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  rw [clamp,smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : -2*t-1 ≤ 0)]
  ring

lemma clamp_top {t : ℝ} (ht : 1 ≤ t) : clamp t = 1 := by
  rw [clamp,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t-1),
    smoothTransition.zero_of_nonpos (by linarith : -2*t-1 ≤ 0)]
  ring

lemma clamp_bottom {t : ℝ} (ht : t ≤ -1) : clamp t = -1 := by
  rw [clamp,smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ -2*t-1)]
  ring

lemma clamp_ne {t : ℝ} (ht : t ≠ 0) : clamp t ≠ 0 := by
  rcases le_or_gt 1 t with h|h
  · rw [clamp_top h];norm_num
  rcases le_or_gt t (-1) with h'|h'
  · rw [clamp_bottom h'];norm_num
  unfold clamp
  rcases lt_or_gt_of_ne ht with hl|hl
  · rw [smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),mul_zero,add_zero]
    exact (add_neg_of_neg_of_nonpos hl (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (smoothTransition.nonneg _))).ne
  rw [smoothTransition.zero_of_nonpos (by linarith : -2*t-1 ≤ 0),mul_zero,add_zero]
  exact (add_pos_of_pos_of_nonneg hl (mul_nonneg
    (by linarith) (smoothTransition.nonneg _))).ne'

def bottom (r : ℝ) : ℂ := r - ↑(bump r)*Complex.I
def warped (z : ℂ) : ℂ := z.re + ↑(clamp z.im * bump z.re)*Complex.I

lemma bottom_ne (r : ℝ) : bottom r ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp [bottom] at h
  have h₁ := bump_near (show |(0:ℝ)| ≤ 1/2 by norm_num)
  simp [bottom,h,h₁,Complex.I_ne_zero] at he

lemma warped_ne {z : ℂ} (hz : z ≠ 0) : warped z ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp [warped] at h
  have h₁ := bump_near (show |(0:ℝ)| ≤ 1/2 by norm_num)
  have h₂ : z.im ≠ 0 := fun h' => hz (Complex.ext h h')
  have h₃ := congrArg Complex.im he
  simp [warped,h,h₁,clamp_ne h₂] at h₃

lemma bottom_smooth : ContDiff ℝ ∞ bottom :=
  Complex.ofRealCLM.contDiff.sub ((Complex.ofRealCLM.contDiff.comp bump_smooth).mul contDiff_const)

lemma warped_smooth : ContDiff ℝ ∞ warped :=
  (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp ((clamp_smooth.comp Complex.imCLM.contDiff).mul
      (bump_smooth.comp Complex.reCLM.contDiff))).mul contDiff_const)

lemma warped_near : warped =ᶠ[𝓝 0] id := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < (1:ℝ)/2 by norm_num)] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  rw [warped,bump_near ((Complex.abs_re_le_norm _).trans hz.le),
    clamp_near ((Complex.abs_im_le_norm _).trans hz.le),mul_one,Complex.re_add_im]
  rfl


def factor (z : ℂ) := ray (warped z) / ray (bottom z.re)

lemma factor_low {z : ℂ} (hz : z.im ≤ -1) : factor z = 1 := by
  rw [factor,warped,clamp_bottom hz,neg_one_mul,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
  simp [bottom]

lemma factor_far {z : ℂ} (hz : 1 ≤ |z.re|) : factor z = 1 := by
  simp [factor,warped,bottom,bump_far hz]

def correction (z : ℂ) := ray z / factor z

lemma correction_near :
    correction =ᶠ[𝓝 (0:ℂ)] (fun z => ray (bottom z.re)) := by
  filter_upwards [warped_near] with z hz
  rw [correction,factor,hz,id_eq]
  exact div_div_cancel (ray z) _

lemma correction_smooth : ContMDiff 𝓘(ℝ,ℂ) (𝓡 1) ∞ correction := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) :=
    ⟨Spin.plane.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin⟩
  have hb (z : ℂ) : ContDiffAt ℝ ∞ (fun v : ℂ => (ray (bottom v.re) : ℂ)) z :=
    (ray_smooth (bottom_ne z.re)).comp (f := fun u : ℂ => bottom u.re) z (bottom_smooth.comp Complex.reCLM.contDiff).contDiffAt
  have hs : ContDiff ℝ ∞ (fun u => (correction u : ℂ)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact (hb 0).congr_of_eventuallyEq (correction_near.fun_comp (fun z => (z : Circle).val))
    have hf : ContDiffAt ℝ ∞ (fun v => (factor v : ℂ)) z := by
      simp only [factor,div_eq_mul_inv]
      exact ((ray_smooth (warped_ne hz)).comp (f := warped) z warped_smooth.contDiffAt).mul
        ((hb z).inv (Circle.coe_ne_zero _))
    simp only [correction,div_eq_mul_inv]
    exact (ray_smooth hz).mul (hf.inv (Circle.coe_ne_zero _))
  exact hs.contMDiff.codRestrict_sphere (fun u => (correction u).property)

end TwoLink.External.Twisted
