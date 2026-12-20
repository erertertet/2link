module

public import TwoLink.External.RoundAxis

/-!
# Straightening the critical charts of the rounded solid torus

A positive scale depending on the disk variable changes the angular
coordinate without changing any radial ray. The disk is scaled
linearly, so the zero angular slice remains an explicit plane.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Round

open Set Function Filter Topology Manifold Metric NormalForm SurgerySpace
open scoped Topology Manifold ContDiff Real

def rawLine : ℝ ≃L[ℝ] E 1 :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self,finrank_euclideanSpace_fin])

lemma len : 0 < ‖rawLine 1‖ := norm_pos_iff.mpr (fun h => one_ne_zero (rawLine.injective (h.trans (map_zero _).symm)))

def line : ℝ ≃L[ℝ] E 1 := (scale ‖rawLine 1‖⁻¹ (inv_ne_zero len.ne')).trans rawLine

lemma norm_line (t : ℝ) : ‖line t‖ = |t| := by
  have h : line t = (‖rawLine 1‖⁻¹*t) • rawLine 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
    rfl
  rw [h,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr len)]
  field_simp [len.ne']

variable {δ : ℝ}

def factor (δ : ℝ) (w : E 2) := √(δ * radius w)
def coeff (δ : ℝ) := √δ * R.scale

lemma factor_pos (hδ : 0 < δ) (w : E 2) : 0 < factor δ w :=
  Real.sqrt_pos.mpr (mul_pos hδ (positive _))

lemma coeff_pos (hδ : 0 < δ) : 0 < coeff δ := mul_pos (Real.sqrt_pos.mpr hδ) R.pos

lemma factor_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (factor δ) :=
  (contDiff_const.mul radius_smooth).sqrt fun w => (mul_pos hδ (positive w)).ne'

def expand (δ : ℝ) (q : ℝ × E 2) := (line (factor δ q.2*q.1),coeff δ • q.2)

def shrink (δ : ℝ) (q : E 1 × E 2) : ℝ × E 2 :=
  (line.symm q.1 / factor δ ((coeff δ)⁻¹ • q.2),(coeff δ)⁻¹ • q.2)

lemma left (hδ : 0 < δ) (q : ℝ × E 2) : shrink δ (expand δ q) = q := by
  simp only [shrink,expand,inv_smul_smul₀ (coeff_pos hδ).ne',line.symm_apply_apply,
    mul_div_cancel_left₀ _ (factor_pos hδ _).ne',Prod.mk.eta]

lemma right (hδ : 0 < δ) (q : E 1 × E 2) : expand δ (shrink δ q) = q := by
  simp only [shrink,expand,smul_inv_smul₀ (coeff_pos hδ).ne',
    mul_div_cancel₀ _ (factor_pos hδ _).ne',line.apply_symm_apply,Prod.mk.eta]

lemma expand_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (expand δ) :=
  (line.contDiff.comp (((factor_smooth hδ).comp contDiff_snd).mul contDiff_fst)).prodMk
    (by fun_prop)

lemma shrink_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (shrink δ) := by
  have h : ContDiff ℝ ∞ (fun q : E 1 × E 2 => (coeff δ)⁻¹ • q.2) :=
    by fun_prop
  exact ((line.symm.contDiff.comp contDiff_fst).div ((factor_smooth hδ).comp h)
    (fun _ => (factor_pos hδ _).ne')).prodMk h

def linearModel (hδ : 0 < δ) :
    (ℝ × E 2) ≃ₘ^∞⟮𝓘(ℝ,ℝ).prod (𝓡 2),𝓘(ℝ,E 1 × E 2)⟯ (E 1 × E 2) where
  toFun := expand δ
  invFun := shrink δ
  left_inv := left hδ
  right_inv := right hδ
  contMDiff_toFun := (expand_smooth hδ).contMDiff.comp
    (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_invFun := (contMDiff_prod_iff _).mpr ((contMDiff_prod_module_iff _).mp
    (shrink_smooth hδ).contMDiff)

def coord (δ : ℝ) (k : Sphere 1) (z : Patch 1 1) := expand δ (axis k z.1,z.2)

lemma coord_local (hδ : 0 < δ) {k : Sphere 1} (hk : u k = 0) :
    IsLocalDiffeomorphAt (Model 1 1) 𝓘(ℝ,E 1 × E 2) ∞ (coord δ k) (k,0) := by
  have he := product_local (axis_local hk) (identity_local (𝓡 2) (0:E 2))
  exact he.comp _ _ ((linearModel hδ).isLocalDiffeomorph _)

lemma coord_on (δ : ℝ) {k : Sphere 1} (hk : u k = 0) (w : E 2) :
    coord δ k (k,w) = (0,coeff δ • w) := by simp [coord,expand,axis_self hk]

lemma coord_zero (δ : ℝ) {k : Sphere 1} (hk : u k = 0) : coord δ k (k,0) = 0 := by
  rw [coord_on _ hk,smul_zero]; rfl

lemma coord_deficit (hδ : 0 < δ) {k : Sphere 1} (hk : u k = 0) {z : Patch 1 1}
    (hz : 0 < den k z.1) :
    ‖(coord δ k z).1‖^2 = δ * radius z.2 * (1-v k*v z.1) := by
  change ‖line (factor δ z.2 * axis k z.1)‖^2 = _
  rw [norm_line,sq_abs,mul_pow,factor,Real.sq_sqrt (mul_pos hδ (positive _)).le,axis_sq hk hz]

lemma coord_plane (hδ : 0 < δ) (k : Sphere 1) (z : Patch 1 1) :
    ‖(coord δ k z).2‖^2 = δ * R.scale^2 * ‖z.2‖^2 := by
  change ‖coeff δ • z.2‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,coeff,mul_pow,Real.sq_sqrt hδ.le]

end TwoLink.External.FibreBody.Height.Round
