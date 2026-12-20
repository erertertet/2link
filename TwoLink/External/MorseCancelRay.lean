module

public import TwoLink.External.MorseCancelWindow
public import TwoLink.External.MorseOrderBuffer

/-!
# A coordinate along a chosen ray and transverse cutoffs
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

variable {k : ℕ}

def axial (p : Sphere k) (v : E (k+1)) : ℝ := inner ℝ v p.val

lemma axial_smooth (p : Sphere k) : ContDiff ℝ ∞ (axial p) :=
  contDiff_id.inner ℝ contDiff_const

lemma axial_bound (p : Sphere k) (v : E (k+1)) : |axial p v| ≤ ‖v‖ := by
  simpa [axial,norm_eq_of_mem_sphere p] using abs_real_inner_le_norm v p.val

lemma axial_sq (p : Sphere k) (v : E (k+1)) : (axial p v)^2 ≤ ‖v‖^2 :=
  sq_le_sq.mpr ((axial_bound _ _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)

lemma axial_self (p : Sphere k) : axial p p.val = 1 := by
  rw [axial,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,one_pow]

lemma axial_smul (p : Sphere k) (v : E (k+1)) (r : ℝ) : axial p (r • v) = r * axial p v := by
  simp [axial,real_inner_smul_left]

lemma axial_line (p : Sphere k) (v : E (k+1)) (r : ℝ) :
    axial p (v+r • p.val) = axial p v+r := by
  rw [axial,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere p,one_pow,mul_one]
  rfl

lemma axial_one_sq (p : Sphere 0) (v : E 1) : (axial p v)^2 = ‖v‖^2 := by
  have hs : v = (v 0 * p.val 0) • p.val := by
    have hn : p.val 0 ^ 2 = 1 := by
      have hh := norm_eq_of_mem_sphere p
      rw [EuclideanSpace.norm_eq] at hh
      have he : |p.val 0| = 1 := by simpa [Real.sqrt_sq_eq_abs] using hh
      rw [← sq_abs,he,one_pow]
    ext i
    fin_cases i
    simp [mul_assoc,← sq,hn]
  conv_lhs => rw [hs,axial_smul,axial_self,mul_one]
  conv_rhs => rw [hs,norm_smul,norm_eq_of_mem_sphere p,mul_one,Real.norm_eq_abs,sq_abs]

variable {δ : ℝ}

def stop (δ : ℝ) (v : E k) : ℝ := 1-rise δ (‖v‖^2)

lemma stop_smooth (k : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (stop (k := k) δ) :=
  contDiff_const.sub ((rise_smooth _).comp (contDiff_id.norm_sq ℝ))

lemma stop_bound (δ : ℝ) (v : E k) : stop δ v ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (rise_bound _ _).2,sub_le_self _ (rise_bound _ _).1⟩

lemma stop_far (hδ : 0 < δ) {w : E k} (h : 2*δ ≤ ‖w‖^2) : stop δ w = 0 := by
  rw [stop,rise_one hδ h,sub_self]

lemma stop_near (hδ : 0 < δ) {w : E k} (h : ‖w‖^2 ≤ δ) : stop δ w = 1 := by
  rw [stop,rise_zero hδ h,sub_zero]

lemma grow_deriv (w : E k) : HasDerivAt (fun t : ℝ => ‖(1+t) • w‖^2) (2*‖w‖^2) 0 := by
  have hh : HasDerivAt (fun t : ℝ => (1+t)^2*‖w‖^2) (2*‖w‖^2) 0 := by
    convert! ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const (‖w‖^2)) using 1
    norm_num
  simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hh

lemma stop_deriv (hδ : 0 < δ) (w : E k) :
    ∃ j ≤ 0, HasDerivAt (fun t : ℝ => stop δ ((1+t) • w)) j 0 := by
  have hs := (((rise_smooth δ).differentiable (by simp) _).hasDerivAt.comp 0
    (grow_deriv w)).const_sub 1
  exact ⟨_,neg_nonpos.mpr (mul_nonneg (rise_mono hδ).deriv_nonneg (by positivity)),hs⟩

end TwoLink.External.Morse.Cancellation
