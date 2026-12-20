module

public import TwoLink.External.ParamRadial

/-!
# A smooth disk map with prescribed projective boundary

The dilation map is injective and has nonsingular differential.
Its restriction to the collar is homogeneous and preserves radii.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube
open scoped ContDiff Topology Manifold

variable (A : Linear)

def fill (x : E 3) : E 3 := scale A x • A x

lemma fill_smooth : ContDiff ℝ ∞ (fill A) := (scale_smooth A).smul A.contDiff

lemma fill_norm (x : E 3) : ‖fill A x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [fill,hx]
  rw [fill,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos A x)]
  exact (le_div_iff₀ (norm_pos_iff.mpr (ne A hx))).mp (scale_le A hx)

lemma fill_order {x y : E 3} (he : fill A x = fill A y) (h : scale A x ≤ scale A y) :
    x = y := by
  have hx := scale_pos A x
  have ht : 1 ≤ scale A y / scale A x := (one_le_div hx).mpr h
  have hy : x = (scale A y / scale A x) • y := by
    apply A.injective
    rw [map_smul,div_eq_inv_mul,mul_smul,← show scale A x • A x = scale A y • A y from he,
      inv_smul_smul₀ hx.ne']
  have hm := scale_mono A y ht
  rw [← hy] at hm
  rw [hy,h.antisymm hm,div_self (scale_pos A y).ne',one_smul]

theorem fill_inj : Injective (fill A) := by
  intro x y he
  rcases le_total (scale A x) (scale A y) with h|h
  · exact fill_order A he h
  exact (fill_order A he.symm h).symm

theorem fill_reg (x : E 3) : Injective (fderiv ℝ (fill A) x) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (fill A) x).toLinearMap)).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  let d := fderiv ℝ (scale A) x
  have h : scale A x • v + d v • x = 0 := by
    apply A.injective
    rw [map_add,map_smul,map_smul,map_zero]
    change fderiv ℝ (scale A • (⇑A)) x v = 0 at hv
    rw [fderiv_smul ((scale_smooth A).differentiable (by simp) x) (A.differentiable x),
      A.hasFDerivAt.fderiv] at hv
    exact hv
  have he := congrArg d h
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,mul_comm (d v),
    ← add_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left
    (add_pos_of_pos_of_nonneg (scale_pos A x) (scale_deriv A x)).ne'
  rw [hz,zero_smul,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (scale_pos A x).ne'

def act (x : Sphere 2) := angle (A x.val)

lemma act_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (act A) := by
  have : Fact (Module.finrank ℝ (E (2+1)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro x
  exact (angle_smooth (ne A (sphere_nonzero x))).comp x
    (A.contDiff.contDiffAt.contMDiffAt.comp x (contMDiff_coe_sphere (E := E (2+1)) (n := 2) x))

lemma act_left (x : Sphere 2) : act A.symm (act A x) = x := by
  rw [act,act,angle_val (ne A (sphere_nonzero x)),FrameTube.normalize,map_smul,
    A.symm_apply_apply]
  exact Uncap.angle_smul x (inv_pos.mpr (norm_pos_iff.mpr (ne A (sphere_nonzero x))))

def projective : Param where
  toFun := act A
  invFun := act A.symm
  left_inv := act_left A
  right_inv := act_left A.symm
  contMDiff_toFun := act_smooth A
  contMDiff_invFun := act_smooth A.symm

theorem collar (x : Sphere 2) {r : ℝ} (hr : 1/2 ≤ r) :
    fill A (r • x.val) = r • (projective A x).val := by
  have hp : 0 < r := by linarith
  have hn : ‖r • x.val‖ = r := by simp [norm_smul,abs_of_pos hp]
  change scale A (r • x.val) • A (r • x.val) = r • (angle (A x.val)).val
  rw [far A (hn.symm ▸ hr),ratio,hn,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
    angle_val (ne A (sphere_nonzero x)),FrameTube.normalize,smul_smul,smul_smul]
  congr 1
  have := norm_pos_iff.mpr (ne A (sphere_nonzero x))
  field_simp

end TwoLink.External.Param
