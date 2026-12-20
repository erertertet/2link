module

public import TwoLink.External.CurveAngle
public import TwoLink.External.RoundRadius

/-!
# Coordinates on the angular factor of the inserted torus
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Round

open Set Filter Function Topology Manifold Metric
open scoped Topology Manifold ContDiff Real

def u (x : Sphere 1) : ℝ := (Spin.unit x).re
def v (x : Sphere 1) : ℝ := (Spin.unit x).im

def north : Sphere 1 := Spin.vector ⟨Complex.I,by change _ ∈ Metric.sphere (0:ℂ) 1; simp⟩
def south : Sphere 1 := Spin.vector ⟨-Complex.I,by change _ ∈ Metric.sphere (0:ℂ) 1; simp⟩

@[simp] lemma north_u : u north = 0 := by
  erw [u,north,Spin.unit_vector]
  rfl
@[simp] lemma north_v : v north = 1 := by
  erw [v,north,Spin.unit_vector]
  rfl
@[simp] lemma south_u : u south = 0 := by
  erw [u,south,Spin.unit_vector]
  simp
@[simp] lemma south_v : v south = -1 := by
  erw [v,south,Spin.unit_vector]
  simp

lemma north_ne : north ≠ south := by
  intro h
  have := congrArg v h
  norm_num at this

lemma unit_sq (x : Sphere 1) : u x ^ 2 + v x ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (Spin.unit x)
  rw [Complex.normSq_apply,Spin.unit_norm,one_pow] at h
  simpa only [u,v,sq] using h

lemma v_le (x : Sphere 1) : |v x| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Spin.unit_norm _)

lemma poles {x : Sphere 1} (h : u x = 0) : x = north ∨ x = south := by
  have he (y : Sphere 1) (hu : u x = u y) (hv : v x = v y) : x = y :=
    Subtype.ext (Spin.plane.injective (Complex.ext hu hv))
  have hv : v x ^ 2 = 1 := by simpa [h] using unit_sq x
  rcases sq_eq_one_iff.mp hv with hv|hv
  · exact .inl (he _ (h.trans north_u.symm) (hv.trans north_v.symm))
  exact .inr (he _ (h.trans south_u.symm) (hv.trans south_v.symm))

lemma smooth_u : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ u :=
  Complex.reCLM.contDiff.contMDiff.comp Spin.unit_smooth

lemma smooth_v : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ v :=
  Complex.imCLM.contDiff.contMDiff.comp Spin.unit_smooth

lemma rot (x : Sphere 1) (t : ℝ) :
    Spin.unit (Curve.rotate t x) =
      (↑(Real.cos (2*π*t)) + ↑(Real.sin (2*π*t))*Complex.I)*Spin.unit x := by
  rw [Curve.rotate,Spin.unit_vector,Circle.coe_mul,Circle.coe_exp,Complex.exp_mul_I,
    Complex.ofReal_cos,Complex.ofReal_sin]
  rfl

lemma rot_v (x : Sphere 1) (t : ℝ) :
    v (Curve.rotate t x) = Real.cos (2*π*t)*v x + Real.sin (2*π*t)*u x := by
  simp only [v,u,rot,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,add_zero,zero_add]

lemma rot_u (x : Sphere 1) (t : ℝ) :
    u (Curve.rotate t x) = Real.cos (2*π*t)*u x - Real.sin (2*π*t)*v x := by
  simp only [v,u,rot,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,add_zero,zero_add]

lemma rotate_dv (x : Sphere 1) :
    HasDerivAt (fun t => v (Curve.rotate t x)) (2*π*u x) 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).const_mul (2*π)
  have h := (ht.cos.mul_const (v x)).add (ht.sin.mul_const (u x))
  simpa only [Pi.add_def,rot_v,mul_zero,Real.sin_zero,neg_zero,zero_mul,mul_one,Real.cos_zero,one_mul,
    zero_add] using h

lemma rotate_du (x : Sphere 1) :
    HasDerivAt (fun t => u (Curve.rotate t x)) (-(2*π*v x)) 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).const_mul (2*π)
  have h := (ht.cos.mul_const (u x)).sub (ht.sin.mul_const (v x))
  simpa only [Pi.sub_def,rot_u,mul_zero,Real.sin_zero,neg_zero,zero_mul,mul_one,Real.cos_zero,one_mul,
    zero_sub] using h

end TwoLink.External.FibreBody.Height.Round
