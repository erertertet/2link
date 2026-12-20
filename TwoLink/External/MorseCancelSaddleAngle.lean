module

public import TwoLink.External.MorseCancelSaddleBound

/-!
# Angular derivative on each positive disk of the deformed saddle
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

lemma edge_rise (hr : 0 < r) (hb : r^2 ≤ 3*d) (ht : t ∈ Icc (α-d) (α+d))
    {v : ℝ} (hv : v ∈ Icc 0 (4*δ)) (hp : 0 < fade δ v) :
    ∃ s > 0, HasDerivAt (F.edge t r) s v := by
  obtain ⟨u,hu,hd⟩ := fade_deriv F.pos v
  have hh := (F.S.tip_deriv _).comp v (((hasDerivAt_id' v).const_sub 1).const_mul r)
  have ht' := mix_deriv hd (hasDerivAt_const v (F.S.hill t)) hh
  refine ⟨_,?_,ht'⟩
  rw [mix,mul_zero,zero_add]
  apply add_pos_of_pos_of_nonneg
  · exact mul_pos hp (mul_pos_of_neg_of_neg (neg_neg_of_pos F.S.k_pos)
      (mul_neg_of_pos_of_neg hr (by norm_num)))
  exact mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr (F.edge_order hb ht hv))

lemma edge_flat {v : ℝ} (hc : fade δ v = 0) :
    HasDerivAt (F.edge t r) 0 v := by
  obtain ⟨s,_,hs⟩ := fade_deriv F.pos v
  have hm : IsLocalMin (fade δ) v :=
    Eventually.of_forall fun u => hc.le.trans (fade_bound δ u).1
  have ht := (F.S.tip_deriv _).comp v (((hasDerivAt_id' v).const_sub 1).const_mul r)
  have hh := mix_deriv hs (hasDerivAt_const v (F.S.hill t)) ht
  rw [hm.hasDerivAt_eq_zero hs,hc,mix_left,zero_mul,add_zero] at hh
  exact hh

lemma edge_path (hx : ‖x‖^2 < 2*δ) (hr : 0 < r) (hb : r^2 ≤ 3*d)
    (ht : t ∈ Icc (α-d) (α+d)) (hq : q ≠ F.B.center x)
    (h : 0 < fade δ (F.B.sq x q) ∨ F.J.w (r^2) < 1 ∧ q ≠ opposite (F.B.center x)) :
    ∃ c : ℝ → Sphere 1, c 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ c 0 ∧
      (∃ s < 0, HasDerivAt (latitude (F.B.center x) ∘ c) s 0) ∧
      ∃ s, (0 < s ∨ s = 0 ∧ F.J.w (r^2) < 1) ∧
        HasDerivAt (F.edge t r ∘ F.B.sq x ∘ c) s 0 := by
  rcases (fade_bound δ (F.B.sq x q)).1.eq_or_lt with ha|ha
  · obtain ⟨hJ,ho⟩ := h.resolve_left ha.not_lt
    obtain ⟨c,hc,hs,hd⟩ := meridian hq ho
    have hh : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (F.B.sq x ∘ c) 0 :=
      (F.B.sq_smooth x (by linarith [F.pos]) (c 0)).comp 0 (f := fun t => (x,c t))
        (contMDiffAt_const.prodMk hs)
    have hh' : fade δ ((F.B.sq x ∘ c) 0) = 0 := by rw [comp_apply,hc,ha]
    have hu := (F.edge_flat (t := t) (r := r) hh').comp 0
      (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
    exact ⟨c,hc,hs,hd,_,.inr ⟨zero_mul _,hJ⟩,hu⟩
  obtain ⟨c,hc,hs,hd,⟨u,hu,hd'⟩⟩ := F.B.move _ hx _ (fade_active F.pos ha) hq
  have ha' : 0 < fade δ ((F.B.sq x ∘ c) 0) := by rwa [comp_apply,hc]
  obtain ⟨v,hv,hdv⟩ := F.edge_rise hr hb ht (F.B.bound x _) ha'
  exact ⟨c,hc,hs,hd,_,.inl (mul_pos hv hu),hdv.comp 0 hd'⟩

lemma angle_slope (ha : 0 < fade δ (‖x‖^2)) (hr : 0 < r) (hb : r^2 ≤ 3*d)
    (ht : α+(r^2-‖x‖^2) ∈ Icc (α-d) (α+d)) (hq : q ≠ F.B.center x)
    (h : 0 < fade δ (F.B.sq x q) ∨ F.J.w (r^2) < 1 ∧ q ≠ opposite (F.B.center x)) :
    AxisSlope F.model (x,r • q.val) := by
  obtain ⟨c,hc,hs,⟨s,hs',hd⟩,u,hu,hd'⟩ :=
    F.edge_path (fade_active F.pos ha) hr hb ht hq h
  let l : ℝ → Seat := fun t => (x,r • (c t).val)
  have hl : ContDiffAt ℝ ∞ l 0 := contDiffAt_const.prodMk
    ((contDiffAt_const (c := r)).smul ((sphere_val_smooth _ _).comp 0 hs).contDiffAt)
  have hi := (F.S.tip_deriv _).comp 0 (hd.const_mul r)
  have hh := mix_deriv (hasDerivAt_const (0:ℝ) (F.J.w (r^2))) hi hd'
  have hm := mix_deriv (hasDerivAt_const (0:ℝ) (fade δ (‖x‖^2)))
    (hasDerivAt_const 0 (α+(r^2-‖x‖^2))) hh
  refine ⟨l,by simp [l,hc],hl,_,?_,hm.congr_of_eventuallyEq ?_⟩
  · simp only [zero_mul,add_zero]
    rw [mix,mul_zero,zero_add]
    have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos F.S.k_pos) (mul_neg_of_pos_of_neg hr hs')
    apply ne_of_gt
    apply mul_pos ha
    rcases hu with hu|⟨rfl,hJ⟩
    · exact mix_pos (F.J.bound _) hp hu
    rw [mix,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr hJ) hp
  exact Eventually.of_forall fun t => F.model_polar x (c t) hr

end Saddle
end TwoLink.External.Morse.Cancellation
