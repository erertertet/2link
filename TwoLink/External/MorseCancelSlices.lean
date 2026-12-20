module

public import TwoLink.External.MorseCancelAngular

/-!
# Uniform angular variation along the slices of a crossing

Strict differentiability controls a difference with both endpoints
moving. This allows the central point of the spherical coordinate to
depend on the first normal parameter.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold

abbrev SquarePlane := E 1 × E 1

variable {j : SquarePlane → E 2} {r : E 2 → E 1}

private lemma slice_lower (hj : DifferentiableAt ℝ j 0)
    (hr : DifferentiableAt ℝ r (j 0))
    (he : (fun v : E 1 => r (j (0,v))) =ᶠ[𝓝 0] id) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : E 1, v ≠ 0 → 3*(ε*‖v‖) < ‖fderiv ℝ j 0 (0,v)‖ := by
  let B := fderiv ℝ r (j 0)
  have hh := (hr.hasFDerivAt.comp 0 hj.hasFDerivAt).comp (0:E 1)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:E 1) (0:E 1))
  have hi := (hh.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (𝕜 := ℝ) _)
  refine ⟨1/(3*(‖B‖+1)),by positivity,fun v hv => ?_⟩
  have h : B (fderiv ℝ j 0 (0,v)) = v := DFunLike.congr_fun hi v
  have hl := B.le_opNorm (fderiv ℝ j 0 (0,v))
  rw [h] at hl
  have hp : 0 < ‖fderiv ℝ j 0 (0,v)‖ :=
    norm_pos_iff.mpr (fun h0 => hv (h.symm.trans (by rw [h0,map_zero])))
  rw [← mul_assoc,← mul_div_assoc, show (3:ℝ)*1/(3*(‖B‖+1)) = 1/(‖B‖+1) by
    field_simp, div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

private lemma acute {x y z : E 2} {ε : ℝ} (h : 3*ε < ‖z‖)
    (hx : ‖x-z‖ ≤ ε) (hy : ‖y-z‖ ≤ ε) : 0 < inner ℝ x y := by
  have hn : ‖x-y‖ < ‖y‖ := by
    rw [show x-y = (x-z)-(y-z) by abel]
    linarith [norm_sub_le (x-z) (y-z),norm_sub_norm_le z y,norm_sub_rev y z]
  have hh := (abs_le.mp (abs_real_inner_le_norm (x-y) y)).1
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
  nlinarith [mul_lt_mul_of_pos_right hn ((norm_nonneg _).trans_lt hn)]

lemma slice_out (hj : ContDiffAt ℝ ∞ j 0) (hr : DifferentiableAt ℝ r (j 0))
    (he : (fun v : E 1 => r (j (0,v))) =ᶠ[𝓝 0] id) :
    ∀ᶠ p in 𝓝 (0:SquarePlane), p.2 ≠ 0 →
      0 < inner ℝ (fderiv ℝ j p (0,p.2)) (j p-j (p.1,0)) := by
  obtain ⟨ε,hε,hlo⟩ := slice_lower (hj.differentiableAt (by simp)) hr he
  have hc := hj.continuousAt_fderiv (by simp)
  have ht : Tendsto (fun p : SquarePlane => (p,(p.1,(0:E 1)))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_const)
  filter_upwards [ht.eventually ((hj.hasStrictFDerivAt_fderiv (by simp)).isLittleO.bound hε),
    hc.eventually (Metric.ball_mem_nhds _ hε)] with p hv hu h
  have hn : ‖((0:E 1),p.2)‖ = ‖p.2‖ := by simp [Prod.norm_def]
  refine acute (hlo _ h) ?_ ?_
  · rw [dist_eq_norm] at hu
    have hb := (fderiv ℝ j p - fderiv ℝ j 0).le_opNorm ((0:E 1),p.2)
    rw [hn] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  have hs : p-(p.1,(0:E 1)) = (0,p.2) := Prod.ext (sub_self _) (sub_zero _)
  rwa [hs,hn] at hv

lemma slice_decrease (q : SquarePlane → Sphere 1)
    (hj : ContDiffAt ℝ ∞ (fun p => (q p).val) 0)
    (hr : DifferentiableAt ℝ r (q 0).val)
    (he : (fun v : E 1 => r (q (0,v)).val) =ᶠ[𝓝 0] id) :
    ∀ᶠ p in 𝓝 (0:SquarePlane), p.2 ≠ 0 → ∃ s < 0, HasDerivAt
      (fun t : ℝ => latitude (q (p.1,0)) (q (p.1,(1+t) • p.2))) s 0 := by
  let j : SquarePlane → E 2 := fun p => (q p).val
  filter_upwards [slice_out hj hr he,(hj.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by simp)] with p h hp hn
  let d := fderiv ℝ j p (0,p.2)
  have hh : 0 < inner ℝ d (j p-j (p.1,0)) := h hn
  have hd : HasDerivAt (fun t : ℝ => j (p.1,(1+t) • p.2)) d 0 := by
    have hq : HasFDerivAt j (fderiv ℝ j p) (p.1,(1+(0:ℝ)) • p.2) := by
      rw [add_zero,one_smul,Prod.mk.eta]
      exact (hp.differentiableAt (by simp)).hasFDerivAt
    have hu : HasDerivAt (fun t : ℝ => (p.1,(1+t) • p.2)) ((0:E 1),p.2) 0 := by
      have ht := (((hasDerivAt_id' (0:ℝ)).smul_const ((0:E 1),p.2)).const_add p)
      rw [one_smul] at ht
      apply ht.congr_of_eventuallyEq
      filter_upwards with t
      exact Prod.ext (by simp) (by simp [add_smul])
    exact HasFDerivAt.comp_hasDerivAt (0:ℝ) hq hu
  have hs (a : SquarePlane) : ‖j a‖ = 1 := norm_eq_of_mem_sphere _
  have ht : inner ℝ d (j p) = 0 := by
    have hz := hd.norm_sq
    simp only [hs,add_zero,one_smul,Prod.mk.eta] at hz
    have h0 := hz.unique (hasDerivAt_const _ _)
    rw [real_inner_comm]
    linarith
  rw [inner_sub_right,ht] at hh
  refine ⟨inner ℝ d (j (p.1,0)),by linarith,?_⟩
  simpa only [inner_zero_right,zero_add,latitude,axial] using hd.inner ℝ
    (hasDerivAt_const 0 (j (p.1,0)))

end TwoLink.External.Morse.Cancellation
