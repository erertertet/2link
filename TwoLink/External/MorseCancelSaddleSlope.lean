module

public import TwoLink.External.MorseCancelSaddleAxis
public import TwoLink.External.MorseCancelSaddleAngle

/-!
# Regularity on the entire deformed handle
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

namespace Saddle

variable {α d β e δ : ℝ} (F : Saddle α d β e δ) {x : E 1} {y : E 2}
  {q : Sphere 1} {r t : ℝ} {z : Seat}

lemma radial_slope (hr : 0 < r) (hb : r^2 ≤ 3*d)
    (ht : α+(r^2-‖x‖^2) ∈ Icc (α-d) (α+d)) (ha : fade δ (F.B.sq x q) = 0)
    (h : F.J.w (r^2) = 1 ∨ q = opposite (F.B.center x)) :
    AxisSlope F.model (x,r • q.val) := by
  let l : ℝ → Seat := fun t => (x,(r+t) • q.val)
  have hl : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have hs := (hasDerivAt_id' (0:ℝ)).const_add r
  have hw : HasDerivAt (fun t => (r+t)^2) (2*r) 0 := by
    convert! hs.pow 2 using 1
    norm_num
  have ht' := (hw.sub_const (‖x‖^2)).const_add α
  let c := latitude (F.B.center x) q
  have hi := (F.S.tip_deriv _).comp 0 (hs.mul_const c)
  obtain ⟨u,hu,hd⟩ := F.S.hill_slope (α+((r+0)^2-‖x‖^2))
  have hm := mix_deriv ((F.J.hd _).comp 0 hw) hi (hd.comp 0 ht')
  have hh := mix_deriv (hasDerivAt_const (0:ℝ) (fade δ (‖x‖^2))) ht' hm
  refine ⟨l,by simp [l],hl,_,?_,hh.congr_of_eventuallyEq ?_⟩
  · simp only [zero_mul,add_zero,comp_apply,one_mul]
    apply ne_of_gt
    apply mix_pos (fade_bound _ _) (by positivity)
    apply add_pos_of_pos_of_nonneg
    · rcases h with h|h
      · rw [h,mix_right]
        positivity
      have hc : c = -1 := by unfold c latitude; rw [h,opposite_axial]
      exact mix_pos (F.J.bound _) (by rw [hc,mul_neg_one,neg_neg]; exact F.S.k_pos)
        (by positivity)
    have hc := F.S.tip_range (F.arg_bound hb c (pole_bound _ _))
    have ht'' := F.S.hill_range ⟨ht.1,ht.2.trans F.S.ab.le⟩
    exact mul_nonneg (mul_nonneg F.J.mono.deriv_nonneg (by positivity))
      (sub_nonneg.mpr (hc.2.trans ht''.1))
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds (by simpa using hr : 0 < r+0))]
    with t ht
  unfold l
  simp only [comp_apply,F.model_polar _ _ ht,polar,edge,ha,mix_left,c]

lemma saddle_polar_slope (hr : 0 < r) (hb : r^2 ≤ 3*d)
    (ht : α+(r^2-‖x‖^2) ∈ Icc (α-d) (α+d)) (q : Sphere 1) :
    AxisSlope F.model (x,r • q.val) := by
  have hh := fade_bound δ (‖x‖^2)
  rcases hh.1.eq_or_lt with h|h
  · exact F.inactive h.symm (smul_ne_zero hr.ne' (sphere_ne q))
  by_cases hq : q = F.B.center x
  · subst q
    rcases hh.2.eq_or_lt with ha|ha
    · exact F.along_center ha hr
    exact F.across_center (fade_active F.pos h) ha hr hb ht
  rcases (fade_bound δ (F.B.sq x q)).1.eq_or_lt with ha|ha
  · by_cases hc : F.J.w (r^2) = 1 ∨ q = opposite (F.B.center x)
    · exact F.radial_slope hr hb ht ha.symm hc
    obtain ⟨hJ,ho⟩ := not_or.mp hc
    exact F.angle_slope h hr hb ht hq (.inr ⟨(F.J.bound _).2.lt_of_ne hJ,ho⟩)
  exact F.angle_slope h hr hb ht hq (.inl ha)

lemma model_slope (hz : z ∈ block 1 2 d) (hh : |height z| ≤ d) :
    AxisSlope F.model z := by
  obtain ⟨x,y⟩ := z
  by_cases hy : y = 0
  · subst y
    rcases (fade_bound δ (‖x‖^2)).1.eq_or_lt with h|h
    · exact F.axis_inactive h.symm
    exact F.axis_core h
  have hp := norm_pos_iff.mpr hy
  have hm : ‖y‖^2 ≤ 3*d :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le (x,y))).trans (block_bound hz)
  have ht : α+(‖y‖^2-‖x‖^2) ∈ Icc (α-d) (α+d) := by
    simp only [height,abs_le] at hh
    constructor <;> linarith [hh.1,hh.2]
  have hs := F.saddle_polar_slope hp hm ht (unit y)
  rwa [unit_val hy,smul_inv_smul₀ hp.ne'] at hs

end Saddle
end TwoLink.External.Morse.Cancellation
