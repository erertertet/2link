module

public import TwoLink.External.SpinRotation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Reducing two moving columns to a complex scalar

Multiply the source by the inverse image of 1. The corrected matrix
fixes 1, and the imaginary part of its second column never vanishes.
The latter varies in a convex subset of the real line, so linear
interpolation gives a smooth extension through invertible matrices.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Manifold FrameTube FrameTube.Disk
open scoped ContDiff Manifold Topology

lemma preconnected : PreconnectedSpace (Sphere 1) :=
  isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < Module.finrank ℝ (E 2) by rw [finrank_euclideanSpace_fin]; decide)) 0 1)

lemma second_column {L : ℂ →L[ℝ] ℂ} (h : L 1 = 1) :
    Injective L ↔ (L Complex.I).im ≠ 0 := by
  constructor
  · intro hi he
    have hh : L Complex.I = L ((L Complex.I).re • (1:ℂ)) := by
      rw [map_smul,h,Complex.real_smul,mul_one]
      exact Complex.ext rfl he
    have h' := congrArg Complex.im (hi hh)
    simp [Complex.real_smul] at h'
  · intro hi
    rw [injective_iff_map_eq_zero]
    intro z hz
    have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    have he' := congrArg L he
    rw [map_add,map_smul,map_smul,h,hz] at he'
    have hm := congrArg Complex.im he'
    simp only [Complex.add_im,Complex.smul_im,Complex.one_im,smul_eq_mul,
      mul_zero,zero_add,Complex.zero_im] at hm
    have him := (mul_eq_zero.mp hm).resolve_right hi
    rw [him,zero_smul,add_zero,Complex.real_smul,mul_one] at he he'
    exact he.symm.trans he'

lemma extend_fixed {A : Sphere 1 → ℂ →L[ℝ] ℂ}
    (hs : Smooth A) (hi : ∀ x, Injective (A x)) (hf : ∀ x, A x 1 = 1) :
    Extends A := by
  let x₀ : Sphere 1 := angle (0 : E 2)
  let B := spread A (A x₀)
  let v := fun x => (A x Complex.I).im
  have hv : Continuous v := Complex.imCLM.continuous.comp
    (hs.continuous.clm_apply continuous_const)
  have := preconnected
  have hc := (isPreconnected_range hv).convex
  refine ⟨B,spread_smooth hs _,fun z => Match.invertible rfl ?_,spread_val _ _⟩
  have he : B z 1 = 1 := by
    change (1 - bump 1 z) • A (angle z) 1 + bump 1 z • A x₀ 1 = 1
    rw [hf,hf,← add_smul,sub_add_cancel,one_smul]
  apply (second_column he).mpr
  have hm : (B z Complex.I).im ∈ range v := by
    change ((1 - bump 1 z) • A (angle z) Complex.I + bump 1 z • A x₀ Complex.I).im ∈ _
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
    exact hc (mem_range_self (angle z)) (mem_range_self x₀)
      (sub_nonneg.mpr (bump 1).le_one) (bump 1).nonneg (sub_add_cancel _ _)
  obtain ⟨x,hx⟩ := hm
  rw [← hx]
  exact (second_column (hf x)).mp (hi x)

theorem reduce_plane {a : Sphere 1 → E 2 →L[ℝ] E 2}
    (hs : Smooth a) (hi : ∀ x, Injective (a x)) :
    ∃ q : Sphere 1 → ℂ, Smooth q ∧ (∀ x, q x ≠ 0) ∧
      Extends (fun x => (a x).comp (rotate (q x))) := by
  let A (x) := plane.toContinuousLinearMap.comp
    ((a x).comp plane.symm.toContinuousLinearMap)
  have hA : Smooth A := postcomp (precomp hs _) _
  have hAi (x) : (A x).IsInvertible :=
    Match.invertible rfl (plane.injective.comp ((hi x).comp plane.symm.injective))
  let q (x) := (A x).inverse 1
  have hq : Smooth q := fun x =>
    ((hAi x).contDiffAt_map_inverse.contMDiffAt.comp x (hA x)).clm_apply contMDiffAt_const
  have he (x) : A x (q x) = 1 := ((hAi x).inverse_apply_eq.mp rfl).symm
  have hn (x) : q x ≠ 0 := fun h => (zero_ne_one : (0:ℂ) ≠ 1) (by simpa [h] using he x)
  let P x := (A x).comp (mul (q x))
  have hp : Smooth P := hA.clm_comp (mul_smooth.contMDiff.comp hq)
  have hpi (x) : Injective (P x) := (hAi x).injective.comp (mul_invertible (hn x)).injective
  have hpf (x) : P x 1 = 1 := by simp [P,mul_apply,he]
  have hb := (Extends.const plane.symm).comp
    ((extend_fixed hp hpi hpf).comp (Extends.const plane))
  refine ⟨q,hq,hn,?_⟩
  convert hb using 1
  funext x
  apply ContinuousLinearMap.ext
  intro z
  exact (plane.symm_apply_apply (a x (rotate (q x) z))).symm

end TwoLink.External.Spin
