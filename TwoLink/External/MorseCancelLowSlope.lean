module

public import TwoLink.External.MorseCancelLow

/-!
# The deformed minimum is regular

There is a nonzero derivative on each polar axis, and outside the angular
support. At all other points there is a strictly increasing meridian.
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

variable {α d b v : ℝ} (W : Window (α-d) (α+d) b v) {n : ℕ}
  (J : Ramp α (α+d)) {p q : Sphere n} {g : Sphere n → ℝ} {r : ℝ}

lemma under_pole (H : Angular p g) (hr : 0 < r) :
    AxisSlope (W.under J p g) (r • p.val) := by
  let l : ℝ → E (n+1) := fun t => (r+t) • p.val
  have hs : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have ht := (hasDerivAt_id' (0:ℝ)).const_add r
  have hd := (W.low_deriv _).comp _ ht
  rw [mul_one] at hd
  refine ⟨l,by simp [l],hs,-W.k,(neg_neg_of_pos W.k_pos).ne,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds (show 0 < r+0 by simpa using hr))]
    with t hh
  unfold l
  rw [comp_apply,W.under_polar J p p g hh,baseWeight,H.center,
    show ∀ s, mix s 1 1 = 1 by intro s; unfold mix; ring,mix_right,latitude,
    axial_self,mul_one,comp_apply]

lemma under_ray (H : Angular p g) (hr : 0 < r) (hd : r^2 ≤ d)
    (hm : baseWeight J g r q = 0 ∨ latitude p q < 0) :
    AxisSlope (W.under J p g) (r • q.val) := by
  let l : ℝ → E (n+1) := fun t => (r+t) • q.val
  have hs : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have ht := (hasDerivAt_id' (0:ℝ)).const_add r
  have hv : HasDerivAt (fun t => α+(r+t)^2) (2*r) 0 := by
    convert! (ht.pow 2).const_add α using 1
    norm_num
  have hw := mix_deriv ((J.hd _).comp _ hv) (hasDerivAt_const 0 1) (hasDerivAt_const 0 (g q))
  have hh := mix_deriv hw (W.profile_deriv.comp _ hv)
    ((W.low_deriv _).comp _ (ht.mul_const (latitude p q)))
  refine ⟨l,by simp [l],hs,_,?_,hh.congr_of_eventuallyEq ?_⟩
  · simp only [comp_apply,add_zero,one_mul,show ∀ s, mix s 0 0 = 0 by intro s; simp [mix],zero_add]
    apply ne_of_gt
    apply add_pos_of_pos_of_nonneg
    · have hp : 0 < deriv W.profile (α+r^2)*(2*r) :=
        mul_pos (W.profile_pos (W.base_interval hd)) (by positivity)
      change 0 < mix (baseWeight J g r q) _ _
      rcases hm with hm|hm
      · rw [hm,mix_left]; exact hp
      exact mix_pos (weight_bound J H _ _) hp (mul_pos_of_neg_of_neg (neg_neg_of_pos W.k_pos) hm)
    have hJ : 0 ≤ deriv J.w (α+r^2)*(2*r) := mul_nonneg J.mono.deriv_nonneg (by positivity)
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hJ (sub_nonpos.mpr (H.bound _).2))
      (sub_nonpos.mpr (W.base_compare q p hd))
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds (show 0 < r+0 by simpa using hr))]
    with t h
  exact W.under_polar J p q g h

lemma under_meridian (H : Angular p g) (hr : 0 < r) (hd : r^2 ≤ d)
    (hm : 0 < baseWeight J g r q) (hp : q ≠ p) (ha : q ≠ opposite p) :
    AxisSlope (W.under J p g) (r • q.val) := by
  obtain ⟨c,hc,hs,⟨s,hs',hd'⟩,t,ht,ht'⟩ := H.move_all hp ha
  let l : ℝ → E (n+1) := fun u => r • (c u).val
  have hl : ContDiffAt ℝ ∞ l 0 :=
    (contDiffAt_const (c := r)).smul ((sphere_val_smooth _ _).comp _ hs).contDiffAt
  have hJ := mix_deriv (hasDerivAt_const (0:ℝ) (J.w (α+r^2)))
    (hasDerivAt_const 0 1) ht'
  have hh := mix_deriv hJ (hasDerivAt_const 0 (W.profile (α+r^2)))
    ((W.low_deriv _).comp _ (hd'.const_mul r))
  refine ⟨l,by simp [l,hc],hl,_,?_,hh.congr_of_eventuallyEq ?_⟩
  · simp only [comp_apply,hc,zero_mul,add_zero]
    apply ne_of_gt
    apply add_pos_of_pos_of_nonneg
    · change 0 < mix (baseWeight J g r q) 0 _
      rw [mix,mul_zero,zero_add]
      exact mul_pos hm (mul_pos_of_neg_of_neg (neg_neg_of_pos W.k_pos)
        (mul_neg_of_pos_of_neg hr hs'))
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (W.base_compare q p hd))
    rw [mix,mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (J.bound _).1 ht
  exact Eventually.of_forall fun t => W.under_polar J p (c t) g hr

lemma under_slope (H : Angular p g) {x : E (n+1)} (hx : ‖x‖^2 ≤ d) :
    AxisSlope (W.under J p g) x := by
  by_cases hz : x = 0
  · subst x; exact W.under_center J p g
  have hp := norm_pos_iff.mpr hz
  have he : ‖x‖ • (unit x).val = x := by rw [unit_val hz,smul_inv_smul₀ hp.ne']
  rw [← he]
  by_cases hm : unit x = p
  · rw [hm]; exact W.under_pole J H hp
  by_cases ha : unit x = opposite p
  · exact W.under_ray J H hp hx (.inr (by rw [ha,latitude,opposite_axial]; norm_num))
  rcases (weight_bound J H ‖x‖ (unit x)).1.eq_or_lt with hh|hh
  · exact W.under_ray J H hp hx (.inl hh.symm)
  exact W.under_meridian J H hp hx hh hm ha

end Window
end TwoLink.External.Morse.Cancellation
