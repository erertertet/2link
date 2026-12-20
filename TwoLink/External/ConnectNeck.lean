module

public import TwoLink.External.ConnectTube
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The radial function of a three-dimensional one-handle

The smooth bump vanishes outside radius R. It crosses height one
precisely at radius R/2, with nonzero derivative in the radial
direction. This gives the waist of the new level.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect.Neck

open scoped Topology ContDiff
open Function Set Metric Filter

def bump (q : ℝ) := Real.exp 1 * expNegInvGlue (4*(1-q)/3)

lemma bump_smooth : ContDiff ℝ ∞ bump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

lemma bump_nonneg (q : ℝ) : 0 ≤ bump q :=
  mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)

lemma bump_zero {q : ℝ} : bump q = 0 ↔ 1 ≤ q := by
  rw [bump,mul_eq_zero,or_iff_right (Real.exp_pos _).ne',expNegInvGlue.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

lemma bump_eq {q : ℝ} (hq : q < 1) : bump q = Real.exp (1 - (4*(1-q)/3)⁻¹) := by
  rw [bump,expNegInvGlue,ite_eq_right (by linarith : ¬4*(1-q)/3 ≤ 0),← Real.exp_add]
  simp only [sub_eq_add_neg]

lemma bump_le_one {q : ℝ} : bump q ≤ 1 ↔ 1/4 ≤ q := by
  rcases lt_or_ge q 1 with h | h
  · rw [bump_eq h,Real.exp_le_one_iff,sub_nonpos,one_le_inv₀ (by linarith : 0 < 4*(1-q)/3)]
    constructor <;> intro h <;> linarith
  rw [bump_zero.mpr h]
  constructor <;> intro <;> linarith

lemma bump_one {q : ℝ} : bump q = 1 ↔ q = 1/4 := by
  rcases lt_or_ge q 1 with h | h
  · rw [bump_eq h,Real.exp_eq_one_iff,sub_eq_zero,eq_comm (a := (1 : ℝ)),inv_eq_one]
    constructor <;> intro h <;> linarith
  rw [bump_zero.mpr h]
  constructor <;> intro <;> linarith

lemma bump_slope : HasDerivAt bump (-4/3) (1/4) := by
  have h : HasDerivAt (fun q : ℝ => 4*(1-q)/3) (-4/3) (1/4) := by
    simpa using (((hasDerivAt_id' ((1:ℝ)/4)).const_sub 1).const_mul 4).div_const 3
  have hs := ((h.inv (by norm_num)).const_sub 1).exp
  have hh : HasDerivAt (fun q : ℝ => Real.exp (1 - (4*(1-q)/3)⁻¹)) (-4/3) (1/4) := by
    convert hs using 1
    norm_num
  apply hh.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1)] with q hq
  exact bump_eq hq

def rise (R : ℝ) (u : E 3) := bump (‖u‖^2 / R^2)

lemma rise_smooth (R : ℝ) : ContDiff ℝ ∞ (rise R) :=
  bump_smooth.comp ((contDiff_norm_sq ℝ).div_const _)

lemma rise_nonneg (R : ℝ) (u : E 3) : 0 ≤ rise R u := bump_nonneg _

variable {R : ℝ} (hR : 0 < R) {u : E 3}
include hR

lemma rise_zero : rise R u = 0 ↔ R ≤ ‖u‖ := by
  rw [rise,bump_zero,le_div_iff₀ (by positivity : 0 < R^2)]
  constructor <;> intro h <;> nlinarith [norm_nonneg u]

lemma rise_le_one : rise R u ≤ 1 ↔ R/2 ≤ ‖u‖ := by
  rw [rise,bump_le_one,le_div_iff₀ (by positivity : 0 < R^2)]
  constructor <;> intro h <;> nlinarith [norm_nonneg u]

lemma rise_one : rise R u = 1 ↔ ‖u‖ = R/2 := by
  rw [rise,bump_one,div_eq_iff (by positivity : R^2 ≠ 0)]
  constructor <;> intro h <;> nlinarith [norm_nonneg u]

lemma slope (h : rise R u = 1) :
    HasDerivAt (fun s : ℝ => rise R (s • u)) (-2/3) 1 := by
  have hu := (rise_one hR).mp h
  have he (s : ℝ) : rise R (s • u) = bump (s^2/4) := by
    rw [rise,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu]
    congr 1
    field_simp
    ring
  have ha := ((hasDerivAt_id' (1:ℝ)).fun_pow 2).div_const 4
  rw [funext he]
  have hb := bump_slope
  have hh : HasDerivAt bump (-4/3) ((1:ℝ)^2/4) := by rw [one_pow];exact hb
  convert hh.comp 1 ha using 1
  · rfl
  norm_num

end TwoLink.External.Meridian.Connect.Neck
