module

public import TwoLink.External.MorseCancelAngular

/-!
# Scalar heights along trajectories in the regular band

Inside the new component one interpolates from the lower affine height
to the positive foot. Outside it one interpolates from the original
height to the negative foot. The relevant intervals are separated.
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

def innerAxis (c t : ℝ) := W.lowAxis (Real.sqrt (t-α)*c)
def plusAxis (r t : ℝ) := W.highAxis (Real.sqrt (β-t+r))
def minusAxis (r t : ℝ) := W.highAxis (-Real.sqrt (β-t+r))
def core (c r t : ℝ) := mix (W.middle.w t) (W.innerAxis c t) (W.plusAxis r t)
def bridge (h c r t : ℝ) := mix h (W.profile t) (W.core c r t)
def outer (h r t : ℝ) := mix (h*W.first.w t) t (W.minusAxis r t)

include W in
lemma in_pos (ht : t ∈ Icc (α+d) (β-e)) : 0 < t-α := by
  linarith [ht.1,W.ua]

include W in
lemma out_pos (ht : t ∈ Icc (α+d) (β-e)) (hr : 0 ≤ r) : 0 < β-t+r := by
  linarith [ht.2,W.bv]

include W in
lemma in_bound (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) :
    (Real.sqrt (t-α)*c)^2 ≤ 4*((β+e)-(α-d)) := by
  have ha : c^2 ≤ 1 := by nlinarith [hc.1,hc.2]
  rw [mul_pow,Real.sq_sqrt (W.in_pos ht).le]
  linarith [mul_le_mul_of_nonneg_left ha (W.in_pos ht).le,ht.1,ht.2,W.ua,W.bv]

include W in
lemma out_bound (ht : t ∈ Icc (α+d) (β-e)) (hr : r ∈ Icc 0 e) :
    (Real.sqrt (β-t+r))^2 ≤ 4*((β+e)-(α-d)) := by
  rw [Real.sq_sqrt (W.out_pos ht hr.1).le]
  linarith [ht.1,ht.2,W.ua,W.bv,hr.2]

lemma core_range (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) (hr : r ∈ Icc 0 e) :
    W.core c r t ∈ Icc (α+d) (β-e) :=
  mix_range (W.middle.bound _) (W.low_range (W.in_bound ht hc)) (W.high_range (W.out_bound ht hr))

lemma core_order (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) (hr : r ∈ Icc 0 e) :
    W.plusAxis r t ≤ W.innerAxis c t := by
  rw [plusAxis,innerAxis]
  linarith [(W.low_bound (W.in_bound ht hc)).1,(W.high_bound (W.out_bound ht hr)).2,W.pos]

lemma profile_order (ht : t ∈ Icc (α+d) (β-e)) (hc : c ∈ Icc (-1) 1) (hr : r ∈ Icc 0 e) :
    W.core c r t ≤ W.profile t := by
  have hh : W.innerAxis c t ≤ W.profile t := by
    rw [innerAxis]
    linarith [(W.low_bound (W.in_bound ht hc)).2,
      (W.profile_bound ⟨W.ua.le.trans ht.1,ht.2⟩).1,W.pos]
  exact mix_upper (W.middle.bound _) hh ((W.core_order ht hc hr).trans hh)

lemma bridge_range (ht : t ∈ Icc (α+d) (β-e)) (hh : h ∈ Icc 0 1)
    (hc : c ∈ Icc (-1) 1) (hr : r ∈ Icc 0 e) :
    W.bridge h c r t ∈ Icc (α+d) (β-e) :=
  mix_range hh (W.profile_range ⟨W.ua.le.trans ht.1,ht.2⟩) (W.core_range ht hc hr)

lemma outer_weight (hh : h ∈ Icc 0 1) (t : ℝ) : h*W.first.w t ∈ Icc 0 1 :=
  ⟨mul_nonneg hh.1 (W.first.bound _).1,(mul_le_mul_of_nonneg_left (W.first.bound _).2 hh.1).trans (by rw [mul_one]; exact hh.2)⟩

lemma outer_range (ht : t ∈ Icc (α+d) (β-e)) (hh : h ∈ Icc 0 1) (hr : r ∈ Icc 0 e) :
    W.outer h r t ∈ Icc (α+d) (β-e) :=
  mix_range (W.outer_weight hh _) ht (W.high_range (by rw [neg_sq]; exact W.out_bound ht hr))

lemma outer_order (ht : t ∈ Icc (α+d) (β-e)) (hr : r ∈ Icc 0 e) :
    0 ≤ deriv W.first.w t*(W.minusAxis r t-t) := by
  apply W.first.rise_nonneg
  intro _ h
  have hb := W.high_bound (z := -Real.sqrt (β-t+r)) (by rw [neg_sq]; exact W.out_bound ht hr)
  rw [minusAxis]
  linarith [hb.1,W.pos]

end Window
end TwoLink.External.Morse.Cancellation
