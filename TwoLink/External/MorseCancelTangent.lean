module

public import TwoLink.External.MorseCancelRay

/-!
# Angular variation in a regular disk on the sphere

The derivative of a sphere parametrization in the radial direction
strictly decreases its scalar product with the central point, sufficiently
close to the center. We use only a differentiable left inverse and C¹
regularity of the parametrization.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

variable {k l : ℕ} {j : E k → E l} {r : E l → E k}

private lemma points_out {x y : E l} (h : ‖x-y‖ < ‖y‖) : 0 < inner ℝ x y := by
  have hh := (abs_le.mp (abs_real_inner_le_norm (x-y) y)).1
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
  nlinarith [mul_lt_mul_of_pos_right h ((norm_nonneg _).trans_lt h)]

private lemma lower_estimate (hj : DifferentiableAt ℝ j 0)
    (hr : DifferentiableAt ℝ r (j 0)) (he : r ∘ j =ᶠ[𝓝 0] id) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : E k, v ≠ 0 → 3*(ε*‖v‖) < ‖fderiv ℝ j 0 v‖ := by
  let B := fderiv ℝ r (j 0)
  have hi := ((hr.hasFDerivAt.comp 0 hj.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id (𝕜 := ℝ) _)
  refine ⟨1/(3*(‖B‖+1)),by positivity,fun v hv => ?_⟩
  have h : B (fderiv ℝ j 0 v) = v := DFunLike.congr_fun hi v
  have hh := B.le_opNorm (fderiv ℝ j 0 v)
  rw [h] at hh
  have hp : 0 < ‖fderiv ℝ j 0 v‖ :=
    norm_pos_iff.mpr (fun h0 => hv (h.symm.trans (by rw [h0,map_zero])))
  rw [← mul_assoc,← mul_div_assoc, show (3:ℝ)*1/(3*(‖B‖+1)) = 1/(‖B‖+1) by
    field_simp, div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

theorem tangent_out (hj : ContDiffAt ℝ ∞ j 0) (hr : DifferentiableAt ℝ r (j 0))
    (he : r ∘ j =ᶠ[𝓝 0] id) :
    ∀ᶠ v in 𝓝 0, v ≠ 0 → 0 < inner ℝ (fderiv ℝ j v v) (j v - j 0) := by
  have hd := hj.differentiableAt (by simp)
  obtain ⟨ε,hε,hlo⟩ := lower_estimate hd hr he
  have hc := hj.continuousAt_fderiv (by simp)
  filter_upwards [hd.hasFDerivAt.isLittleO.bound hε,
    hc.eventually (Metric.ball_mem_nhds _ hε)] with v hv hu h
  simp only [sub_zero] at hv
  rw [dist_eq_norm] at hu
  have hb := (fderiv ℝ j v - fderiv ℝ j 0).le_opNorm v
  have hh := hb.trans (mul_le_mul_of_nonneg_right hu.le (norm_nonneg v))
  change ‖fderiv ℝ j v v - fderiv ℝ j 0 v‖ ≤ ε*‖v‖ at hh
  specialize hlo v h
  apply points_out
  have heq : fderiv ℝ j v v - (j v - j 0) =
      (fderiv ℝ j v v - fderiv ℝ j 0 v) - (j v - j 0 - fderiv ℝ j 0 v) := by abel
  rw [heq]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  linarith [norm_sub_norm_le (fderiv ℝ j 0 v) (j v-j 0),
    norm_sub_rev (j v-j 0) (fderiv ℝ j 0 v)]

lemma grow_tangent (v : E k) : HasDerivAt (fun t : ℝ => (1+t) • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).const_add 1).smul_const v

theorem tangent_decrease {j : E k → E (l+1)} {r : E (l+1) → E k}
    (hj : ContDiffAt ℝ ∞ j 0) (hr : DifferentiableAt ℝ r (j 0))
    (he : r ∘ j =ᶠ[𝓝 0] id) (hs : ∀ x, ‖j x‖ = 1)
    (q : Sphere l) (hq : j 0 = q.val) :
    ∀ᶠ v in 𝓝 0, v ≠ 0 → ∃ s < 0,
      HasDerivAt (fun t : ℝ => axial q (j ((1+t) • v))) s 0 := by
  filter_upwards [tangent_out hj hr he,(hj.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by simp)] with v h hv hn
  specialize h hn
  have hd := (hv.differentiableAt (by simp)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => j ((1+t) • v)) (fderiv ℝ j v v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt _ _ (grow_tangent v)
    simpa using hd
  have ht : inner ℝ (fderiv ℝ j v v) (j v) = 0 := by
    have hz := hc.norm_sq
    simp only [hs,add_zero,one_smul] at hz
    have h0 := hz.unique (hasDerivAt_const _ _)
    rw [real_inner_comm]
    linarith
  rw [inner_sub_right,ht,hq] at h
  refine ⟨inner ℝ (fderiv ℝ j v v) q.val,by linarith,?_⟩
  simpa only [inner_zero_right,zero_add,axial] using hc.inner ℝ (hasDerivAt_const 0 q.val)

end TwoLink.External.Morse.Cancellation
