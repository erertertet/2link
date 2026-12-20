module

public import TwoLink.External.MorseCancelBridge

/-!
# Nonvanishing derivatives in the regular band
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

namespace Window

variable {α d β e h c r t : ℝ} (W : Window (α-d) (α+d) (β-e) (β+e))

lemma plus_deriv (ht : t ∈ Icc (α+d) (β-e)) (hr : 0 ≤ r) :
    ∃ s < 0, HasDerivAt (W.plusAxis r) s t := by
  have hp := W.out_pos ht hr
  have hd := (((hasDerivAt_id' t).const_sub β).add_const r).sqrt hp.ne'
  exact ⟨_,mul_neg_of_pos_of_neg W.k_pos (div_neg_of_neg_of_pos (by norm_num)
    (by positivity)),(W.high_deriv _).comp t hd⟩

lemma minus_deriv (ht : t ∈ Icc (α+d) (β-e)) (hr : 0 ≤ r) :
    ∃ s > 0, HasDerivAt (W.minusAxis r) s t := by
  have hp := W.out_pos ht hr
  have hd := (((hasDerivAt_id' t).const_sub β).add_const r).sqrt hp.ne'
  exact ⟨_,mul_pos W.k_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num)
    (by positivity))),(W.high_deriv _).comp t hd.neg⟩

lemma inner_deriv (ht : t ∈ Icc (α+d) (β-e)) (hc : 0 < c) :
    ∃ s < 0, HasDerivAt (W.innerAxis c) s t := by
  have hp := W.in_pos ht
  have hd := ((hasDerivAt_id' t).sub_const α).sqrt hp.ne'
  exact ⟨_,mul_neg_of_neg_of_pos (neg_neg_of_pos W.k_pos) (by positivity),
    (W.low_deriv _).comp t (hd.mul_const c)⟩

lemma core_deriv (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) (hp : 0 < c)
    (hr : r ∈ Icc 0 e) : ∃ s < 0, HasDerivAt (W.core c r) s t := by
  obtain ⟨s,hs,hs'⟩ := W.inner_deriv ht hp
  obtain ⟨u,hu,hu'⟩ := W.plus_deriv ht hr.1
  exact ⟨_,add_neg_of_neg_of_nonpos (mix_neg (W.middle.bound _) hs hu)
    (mul_nonpos_of_nonneg_of_nonpos W.middle.mono.deriv_nonneg
      (sub_nonpos.mpr (W.core_order ht hc hr))),mix_deriv (W.middle.hd _) hs' hu'⟩

lemma outer_deriv (ht : t ∈ Icc (α+d) (β-e)) (hh : h ∈ Icc 0 1)
    (hr : r ∈ Icc 0 e) : ∃ s > 0, HasDerivAt (W.outer h r) s t := by
  obtain ⟨s,hs,hd⟩ := W.minus_deriv ht hr.1
  refine ⟨_,add_pos_of_pos_of_nonneg (mix_pos (W.outer_weight hh t) one_pos hs) ?_,
    mix_deriv ((W.first.hd t).const_mul h) (hasDerivAt_id' t) hd⟩
  rw [mul_assoc]
  exact mul_nonneg hh.1 (W.outer_order ht hr)

lemma bridge_deriv (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) (hr : r ∈ Icc 0 e)
    (hh : h = 0 ∨ h = 1 ∧ 0 < c) : ∃ s ≠ 0, HasDerivAt (W.bridge h c r) s t := by
  rcases hh with rfl|⟨rfl,hp⟩
  · refine ⟨_,(W.profile_pos ⟨W.ua.le.trans ht.1,ht.2⟩).ne',
      W.profile_deriv.congr_of_eventuallyEq ?_⟩
    exact Eventually.of_forall fun _ => mix_left _ _
  obtain ⟨s,hs,hd⟩ := W.core_deriv ht hc hp hr
  exact ⟨s,hs.ne,hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => mix_right _ _)⟩

lemma bridge_horiz {l a b : ℝ → ℝ} {s u v : ℝ}
    (ht : t ∈ Icc (α+d) (β-e)) (h : 0 < l 0)
    (hc : a 0 ∈ Icc (-1) 1) (hr : b 0 ∈ Icc 0 e)
    (hl : HasDerivAt l s 0) (ha : HasDerivAt a u 0) (hb : HasDerivAt b v 0)
    (hs : s ≤ 0) (hu : u < 0) (hv : 0 < v) :
    ∃ j > 0, HasDerivAt (fun x => W.bridge (l x) (a x) (b x) t) j 0 := by
  have hp := W.out_pos ht hr.1
  have hq := W.in_pos ht
  have hi := (W.low_deriv _).comp 0 (ha.const_mul (Real.sqrt (t-α)))
  have ho := (W.high_deriv _).comp 0 ((hb.const_add (β-t)).sqrt hp.ne')
  have hm := mix_deriv (hasDerivAt_const (0:ℝ) (W.middle.w t)) hi ho
  have hd := mix_deriv hl (hasDerivAt_const 0 (W.profile t)) hm
  refine ⟨_,?_,hd⟩
  simp only [zero_mul,add_zero,comp_apply]
  apply add_pos_of_pos_of_nonneg
  · rw [mix,mul_zero,zero_add]
    apply mul_pos h
    exact mix_pos (W.middle.bound _)
      (mul_pos_of_neg_of_neg (neg_neg_of_pos W.k_pos)
        (mul_neg_of_pos_of_neg (by positivity) hu)) (mul_pos W.k_pos (by positivity))
  exact mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr (W.profile_order ht hc hr))

end Window
end TwoLink.External.Morse.Cancellation
