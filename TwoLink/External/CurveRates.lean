module

public import TwoLink.External.CurveWindow
import all Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The two traversals have nonzero speed away from the joins

The core of the new tube travels along the old circle in two steps.
The twisted old circle returns along the ribbon in one step.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Real
open scoped ContDiff

lemma glue_speed {x : ℝ} (hx : 0 < x) : 0 < deriv expNegInvGlue x := by
  have he : expNegInvGlue =ᶠ[𝓝 x] (fun u : ℝ => exp (-u⁻¹)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)
  have hh := ((hasDerivAt_id' x).inv hx.ne').neg.exp
  rw [he.deriv_eq,show deriv (fun u : ℝ => exp (-u⁻¹)) x = _ from hh.deriv]
  simp only [neg_div,neg_neg]
  positivity

lemma transition_speed {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < deriv smoothTransition x := by
  have hx' := sub_pos.mpr hx.2
  have hp := glue_speed hx.1
  have hq := glue_speed hx'
  have h₁ := expNegInvGlue.pos_of_pos hx.1
  have h₂ := expNegInvGlue.pos_of_pos hx'
  have hd (t : ℝ) := (expNegInvGlue.contDiff.differentiable (n := 1) (by simp) t).hasDerivAt
  have h := (hd x).div ((hd x).add ((hd (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)))
    (smoothTransition.pos_denom x).ne'
  rw [show deriv smoothTransition x = _ from h.deriv]
  exact div_pos (by simp only [Pi.add_apply,comp_apply]; nlinarith [mul_pos hp h₂,mul_pos hq h₁])
    (sq_pos_of_pos (smoothTransition.pos_denom x))

lemma transition_strict : StrictMonoOn smoothTransition (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) smoothTransition.continuous.continuousOn
    (fun x hx => transition_speed (by rwa [interior_Icc] at hx))

namespace Window

variable (W : Window) {p r L : ℝ}

lemma center_smooth : ContDiff ℝ ∞ W.center := by unfold center;fun_prop

@[simp] lemma center_zero : W.center 0 = W.m := by simp [center]

@[simp] lemma center_left : W.center (-1) = 0 := by
  simp [center,smoothTransition.one,smoothTransition.zero_of_nonpos (show (-1:ℝ) ≤ 0 by norm_num)]

@[simp] lemma center_right : W.center 1 = W.d := by
  simp [center,smoothTransition.one,smoothTransition.zero_of_nonpos (show (-1:ℝ) ≤ 0 by norm_num)]

lemma center_speed (hp : p ∈ Ioo (-1:ℝ) 1) (hn : p ≠ 0) : 0 < deriv W.center p := by
  have hd (t : ℝ) := (smoothTransition.contDiff.differentiable (n := 1) (by simp) t).hasDerivAt
  have h := ((((hd (-p)).comp p (hasDerivAt_id' p).neg).const_mul W.m).const_sub W.m).add
    ((hd p).const_mul (W.d-W.m))
  rw [show deriv W.center p = _ from h.deriv]
  rcases lt_or_gt_of_ne hn with h'|h'
  · have h₁ := transition_speed (x := -p) ⟨by linarith,by linarith [hp.1]⟩
    have h₂ : 0 ≤ deriv smoothTransition p := smoothTransition.monotone.deriv_nonneg
    nlinarith [mul_pos W.lo h₁,mul_nonneg (sub_nonneg.mpr W.hi.le) h₂]
  have h₁ := transition_speed (x := p) ⟨h',hp.2⟩
  have h₂ : 0 ≤ deriv smoothTransition (-p) := smoothTransition.monotone.deriv_nonneg
  nlinarith [mul_pos (sub_pos.mpr W.hi) h₁,mul_nonneg W.lo.le h₂]

lemma center_strict : StrictMonoOn W.center (Icc (-1) 1) := by
  intro x hx y hy h
  have h₁ := smoothTransition.monotone h.le
  have h₂ := smoothTransition.monotone (neg_le_neg h.le)
  unfold center
  rcases le_total y 0 with h'|h'
  · have hl := transition_strict (a := -y) (b := -x)
      ⟨by linarith,by linarith [hy.1]⟩ ⟨by linarith,by linarith [hx.1]⟩ (by linarith)
    exact add_lt_add_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_left hl W.lo) _)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr W.hi.le))
  rcases le_or_gt 0 x with h''|h''
  · have hr := transition_strict (a := x) (b := y) ⟨h'',hx.2⟩ ⟨h',hy.2⟩ h
    exact add_lt_add_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ W.lo.le) _)
      (mul_lt_mul_of_pos_left hr (sub_pos.mpr W.hi))
  have hl : smoothTransition (-y) < smoothTransition (-x) := by
    rw [smoothTransition.zero_of_nonpos (by linarith : -y ≤ 0)]
    exact smoothTransition.pos_of_pos (by linarith)
  exact add_lt_add_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_left hl W.lo) _)
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr W.hi.le))

lemma center_range (hp : p ∈ Icc (-1:ℝ) 1) : W.center p ∈ Icc 0 W.d := by
  have h := W.center_strict.monotoneOn
  exact ⟨W.center_left.symm.trans_le (h ⟨le_rfl,by norm_num⟩ hp hp.1),
    (h hp ⟨by norm_num,le_rfl⟩ hp.2).trans_eq W.center_right⟩


lemma flow_speed (hr : r ∈ Ioo 0 W.d) : 0 < deriv W.flow r := by
  have hh : r / W.d ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 W.pos,(div_lt_one W.pos).mpr hr.2⟩
  have h := ((smoothTransition.contDiff.differentiable (n := 1)
    (by simp) (r/W.d)).hasDerivAt).comp r ((hasDerivAt_id' r).div_const W.d)
  rw [show deriv W.flow r = _ from h.deriv]
  exact mul_pos (transition_speed hh) (div_pos one_pos W.pos)

lemma flow_mono : Monotone W.flow :=
  fun _ _ h => smoothTransition.monotone (div_le_div_of_nonneg_right h W.pos.le)

def time (L r : ℝ) := L * (1-W.flow r)

lemma time_smooth (L : ℝ) : ContDiff ℝ ∞ (W.time L) :=
  contDiff_const.mul (contDiff_const.sub W.flow_smooth)

lemma time_anti (hL : 0 < L) : StrictAntiOn (W.time L) (Icc 0 W.d) := by
  have hs : StrictMonoOn W.flow (Icc 0 W.d) := strictMonoOn_of_deriv_pos
    (convex_Icc 0 W.d) W.flow_smooth.continuous.continuousOn
    (fun x hx => W.flow_speed (by rwa [interior_Icc] at hx))
  exact fun _ ha _ hb h => mul_lt_mul_of_pos_left (sub_lt_sub_left (hs ha hb h) _) hL

lemma time_speed (hL : 0 < L) (hr : r ∈ Ioo 0 W.d) : deriv (W.time L) r < 0 := by
  have h := (((W.flow_smooth.differentiable (by simp) r).hasDerivAt).const_sub 1).const_mul L
  rw [show deriv (W.time L) r = _ from h.deriv]
  exact mul_neg_of_pos_of_neg hL (neg_neg_of_pos (W.flow_speed hr))

lemma time_range (hL : 0 < L) (r : ℝ) : W.time L r ∈ Icc 0 L :=
  ⟨mul_nonneg hL.le (sub_nonneg.mpr (W.flow_range r).2),
    mul_le_of_le_one_right hL.le (sub_le_self _ (W.flow_range r).1)⟩

@[simp] lemma time_zero (L : ℝ) : W.time L 0 = L := by
  rw [time,W.flow_before le_rfl,sub_zero,mul_one]

@[simp] lemma time_end (L : ℝ) : W.time L W.d = 0 := by
  rw [time,W.flow_after le_rfl,sub_self,mul_zero]

lemma time_surj (L : ℝ) : Icc 0 L ⊆ W.time L '' Icc 0 W.d := by
  have h := intermediate_value_Icc' W.pos.le (W.time_smooth L).continuous.continuousOn
  rwa [W.time_zero,W.time_end] at h

end Window
end TwoLink.External.Curve
