module

public import TwoLink.External.TwistedMovePhase

/-!
# The upper boundary is a single twist

Rotate the upper half-plane by a quarter turn so the entire path lies
in the domain of the principal logarithm. Its argument gives a global
smooth lift including both regions on which the phase is constant.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Twisted

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold ComplexConjugate

def top (r : ℝ) : ℂ := r + ↑(bump r)*Complex.I

def shifted (r : ℝ) : ℂ := ↑(bump r) - ↑r * Complex.I

lemma shifted_slit (r : ℝ) : shifted r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : r = 0
  · left
    simp [shifted,h,bump_near (show |(0:ℝ)| ≤ 1/2 by norm_num)]
  right
  simp [shifted,h]

lemma shifted_smooth : ContDiff ℝ ∞ shifted :=
  (Complex.ofRealCLM.contDiff.comp bump_smooth).sub
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

def profile (u : ℝ) : ℝ := -(shifted (-u)).arg / π - 1/2

lemma profile_smooth : ContDiff ℝ ∞ profile := by
  have hs : ContDiff ℝ ∞ (fun r => (shifted r).arg) := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    have h : ContDiffAt ℝ ∞ Complex.log (shifted r) :=
      (Complex.contDiffAt_log (shifted_slit r)).restrict_scalars ℝ
    simp_rw [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp (f := Complex.log ∘ shifted) r
      (h.comp r shifted_smooth.contDiffAt)
  exact ((hs.comp contDiff_id.neg).neg.div_const π).sub contDiff_const

lemma profile_valid : Curve.Profile (-1) profile := by
  refine ⟨Or.inr rfl,profile_smooth,-1,1,by norm_num,?_,?_⟩
  · intro t ht
    have hp : 0 < -t := by linarith
    have he : shifted (-t) = ↑(-t) * (-Complex.I) := by
      rw [shifted,bump_far (by rw [abs_of_pos hp];linarith),Complex.ofReal_zero,zero_sub,mul_neg]
    rw [profile,he,Complex.arg_ofReal_mul hp,Complex.arg_neg_I]
    field_simp
    ring
  · intro t ht
    have hp : 0 < t := by linarith
    have he : shifted (-t) = ↑t * Complex.I := by
      rw [shifted,bump_far (by rw [abs_neg,abs_of_pos hp];exact ht)]
      simp
    rw [profile,he,Complex.arg_ofReal_mul hp,Complex.arg_I]
    field_simp
    ring

lemma bottom_conj (r : ℝ) : bottom r = conj (top r) := by simp [bottom,top,sub_eq_add_neg]

lemma top_ne (r : ℝ) : top r ≠ 0 := by
  intro h
  exact bottom_ne r (by rw [bottom_conj,h,map_zero])

lemma bottom_ray (r : ℝ) : ray (bottom r) = (ray (top r))⁻¹ := by
  apply Subtype.ext
  rw [ray_coe (bottom_ne r),Circle.coe_inv_eq_conj,ray_coe (top_ne r),bottom_conj,
    Complex.norm_conj,map_div₀,Complex.conj_ofReal]

lemma shifted_ray (r : ℝ) : (ray (shifted r) : ℂ) = -Complex.I * ↑(ray (top r)) := by
  have he : shifted r = -Complex.I * top r := by
    rw [top,shifted]
    linear_combination ↑(bump r) * Complex.I_sq
  rw [ray_coe (Complex.slitPlane_ne_zero (shifted_slit r)),ray_coe (top_ne r),he,
    norm_mul,norm_neg,Complex.norm_I,one_mul,mul_div_assoc]

lemma factor_high {z : ℂ} (hz : 1 ≤ z.im) :
    factor z = Circle.exp (2*π*(-profile (-z.re))) := by
  have hf : warped z = top z.re := by rw [warped,clamp_top hz,one_mul];rfl
  rw [factor,hf,bottom_ray,div_inv_eq_mul,profile,neg_neg]
  have he (x : ℝ) : 2 * π * -(-x / π - 1/2) = x+x+π := by field_simp;ring
  rw [he,Circle.exp_add,Circle.exp_add]
  apply Subtype.ext
  rw [Circle.coe_mul,Circle.coe_mul,Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I]
  change _ = (ray (shifted z.re) : ℂ) * ↑(ray (shifted z.re)) * -1
  rw [shifted_ray]
  linear_combination ↑(ray (top z.re)) ^ 2 * Complex.I_sq

end TwoLink.External.Twisted
