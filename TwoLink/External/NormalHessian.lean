module

public import TwoLink.External.MorseNormal
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nondegeneracy of the signed quadratic local model

Compute the Hessian at a zero of a smooth coordinate map. The second
derivatives of the coordinates drop out, so any invertible change of
variables preserves nondegeneracy.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open Function Set Filter Topology Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace

variable {n k l : ℕ} {a : E n}

def square (u : E n → E k) (x : E n) : ℝ := ‖u x‖^2

lemma square_hessian {u : E n → E k} (hu : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ u x) (hz : u a = 0)
    (v w : E n) : fderiv ℝ (fderiv ℝ (square u)) a v w =
      2 * ⟪fderiv ℝ u a v,fderiv ℝ u a w⟫ := by
  let ev : Dual n →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have h : ev ∘ fderiv ℝ (square u) =ᶠ[𝓝 a]
      fun x => 2 * ⟪u x,fderiv ℝ u x w⟫ := by
    filter_upwards [hu] with x hx
    have he := (hx.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv
    change fderiv ℝ (fun y => ‖u y‖^2) x w = _
    rw [he]
    simp [two_smul,two_mul]
  have hd : DifferentiableAt ℝ (fderiv ℝ (square u)) a :=
    ((hu.self_of_nhds.norm_sq ℝ).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun x => fderiv ℝ u x w) a :=
    ((hu.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)
  have hf := hu.self_of_nhds.differentiableAt (by simp)
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ev.differentiableAt hd,ev.fderiv,
    fderiv_const_mul (hf.inner ℝ hg)] at he
  have he' := DFunLike.congr_fun he v
  change fderiv ℝ (fderiv ℝ (square u)) a v w =
    (2:ℝ) * (fderiv ℝ (fun x => ⟪u x,fderiv ℝ u x w⟫) a v) at he'
  rw [he',fderiv_inner_apply ℝ hf hg,hz,inner_zero_left,zero_add]

lemma square_critical {u : E n → E k} (hu : ContDiffAt ℝ ∞ u a) (hz : u a = 0) :
    fderiv ℝ (square u) a = 0 := by
  unfold square
  rw [(hu.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv,hz]
  simp

lemma quadratic {f : E n → ℝ} {u : E n → E k} {v : E n → E l} {c : ℝ}
    (hu : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ u x) (hv : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ v x)
    (hu₀ : u a = 0) (hv₀ : v a = 0)
    (hd : Bijective ((fderiv ℝ u a).prod (fderiv ℝ v a)))
    (he : ∀ᶠ y in 𝓝 a, f y = c + ‖v y‖^2 - ‖u y‖^2) :
    fderiv ℝ f a = 0 ∧ Surjective (fderiv ℝ (fderiv ℝ f) a) := by
  have hg : fderiv ℝ f =ᶠ[𝓝 a] fderiv ℝ (square v) - fderiv ℝ (square u) := by
    filter_upwards [eventually_eventually_nhds.mpr he,hu,hv] with x hx hu' hv'
    have he' : f =ᶠ[𝓝 x] (fun y => c + square v y) - square u := hx
    have hu'' : DifferentiableAt ℝ (square u) x :=
      (hu'.norm_sq ℝ).differentiableAt (by simp)
    have hv'' : DifferentiableAt ℝ (square v) x :=
      (hv'.norm_sq ℝ).differentiableAt (by simp)
    rw [he'.fderiv_eq,fderiv_sub (hv''.const_add _) hu'',fderiv_const_add]
    rfl
  constructor
  · rw [hg.self_of_nhds,Pi.sub_apply,square_critical hu.self_of_nhds hu₀,
      square_critical hv.self_of_nhds hv₀,sub_zero]
  have du : DifferentiableAt ℝ (fderiv ℝ (square u)) a :=
    ((hu.self_of_nhds.norm_sq ℝ).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dv : DifferentiableAt ℝ (fderiv ℝ (square v)) a :=
    ((hv.self_of_nhds.norm_sq ℝ).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [hg.fderiv_eq,fderiv_sub dv du]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fderiv ℝ (square v)) a - fderiv ℝ (fderiv ℝ (square u)) a).toLinearMap)
    (dim_dual n)).mp
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨z,hz⟩ := hd.2 (-(fderiv ℝ u a w),fderiv ℝ v a w)
  have hz₁ : fderiv ℝ u a z = -(fderiv ℝ u a w) := congrArg Prod.fst hz
  have hz₂ : fderiv ℝ v a z = fderiv ℝ v a w := congrArg Prod.snd hz
  have h := DFunLike.congr_fun hw z
  change fderiv ℝ (fderiv ℝ (square v)) a w z - fderiv ℝ (fderiv ℝ (square u)) a w z = 0 at h
  rw [square_hessian hv hv₀,square_hessian hu hu₀,hz₁,hz₂,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  apply hd.1
  rw [map_zero]
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖fderiv ℝ v a w‖] :
    ‖fderiv ℝ u a w‖ = 0)) (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖fderiv ℝ u a w‖] :
      ‖fderiv ℝ v a w‖ = 0))

end TwoLink.External.Morse
