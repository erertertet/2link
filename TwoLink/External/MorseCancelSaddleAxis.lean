module

public import TwoLink.External.MorseCancelSaddleBound

/-!
# Nonzero derivatives on the selected ray and off the transverse support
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

lemma axis_core (h : 0 < fade δ (‖x‖^2)) :
    AxisSlope F.model (x,0) := by
  let p := F.B.center x
  let l : ℝ → Seat := fun t => (x,t • p.val)
  have hl : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have h0 : l 0 = (x,0) := by simp [l]
  have ht : HasDerivAt (fun t => old α (l t)) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ => t • p.val) p.val 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const p.val
    have hh := (hp.norm_sq.sub_const (‖x‖^2)).const_add α
    rw [zero_smul,inner_zero_left,mul_zero] at hh
    exact hh
  have he : Tendsto l (𝓝 0) (𝓝 (x,0)) := h0 ▸ hl.continuousAt.tendsto
  have hi : HasDerivAt (F.innerPart ∘ l) (-F.S.k) 0 := by
    apply (F.S.tip_deriv 0).congr_of_eventuallyEq
    filter_upwards [he.eventually (F.along_axis x)] with t hh
    rw [comp_apply,hh,axis]
    simp [l,p,axial_smul,axial_self]
  have hd := mix_deriv (hasDerivAt_const 0 (fade δ (‖x‖^2))) ht hi
  refine ⟨l,h0,hl,_,?_,hd⟩
  rw [mix,mul_zero,zero_add,zero_mul,add_zero]
  exact mul_ne_zero h.ne' (neg_neg_of_pos F.S.k_pos).ne

lemma axis_inactive (h : fade δ (‖x‖^2) = 0) :
    AxisSlope F.model (x,0) := by
  let l : ℝ → Seat := fun t => ((1+t) • x,0)
  have hl : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have hn : x ≠ 0 := fun he => one_ne_zero ((fade_small F.pos
    (by simpa [he] using F.pos.le : ‖x‖^2 ≤ δ)).symm.trans h)
  obtain ⟨s,_,hs⟩ := stop_deriv F.pos x
  have hm : IsLocalMin (fun t : ℝ => stop δ ((1+t) • x)) 0 := by
    filter_upwards with t
    simp only [add_zero,one_smul]
    change fade δ (‖x‖^2) ≤ _
    rw [h]
    exact (stop_bound _ _).1
  have h0 := hm.hasDerivAt_eq_zero hs
  have ht : HasDerivAt (fun t => old α (l t)) (-(2*‖x‖^2)) 0 :=
    ((grow_deriv x).const_sub (‖(0:E 2)‖^2)).const_add α
  have hi : HasDerivAt (F.innerPart ∘ l) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (F.S.tip 0)).congr_of_eventuallyEq
    filter_upwards with t
    simp [l,F.on_axis,axis,axial]
  have hd := mix_deriv hs ht hi
  refine ⟨l,by simp [l],hl,_,?_,hd⟩
  have hh : stop δ x = 0 := h
  rw [add_zero,one_smul,hh,mix_left,h0,zero_mul,add_zero]
  have hp := norm_pos_iff.mpr hn
  exact neg_ne_zero.mpr (by positivity)

lemma inactive (h : fade δ (‖x‖^2) = 0) (hy : y ≠ 0) :
    AxisSlope F.model (x,y) := by
  let l : ℝ → Seat := fun t => (x,(1+t) • y)
  have hl : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have ht : HasDerivAt (fun t => old α (l t)) (2*‖y‖^2) 0 :=
    ((grow_deriv y).sub_const (‖x‖^2)).const_add α
  have hp := norm_pos_iff.mpr hy
  refine ⟨l,by simp [l],hl,_,by exact (show 0 < 2*‖y‖^2 by positivity).ne',
    ht.congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun t => by simp [l,model,stopX,h]

lemma axis_polar (hx : ‖x‖^2 < 4*δ) (hr : 0 < r) :
    F.model (x,r • (F.B.center x).val) =
      mix (fade δ (‖x‖^2)) (α+(r^2-‖x‖^2)) (F.S.tip r) := by
  rw [F.model_polar _ _ hr]
  dsimp only [polar,latitude]
  rw [axial_self,F.B.zero x hx,edge,
    fade_small F.pos F.pos.le,mix_right,sub_zero,mul_one]
  rw [show ∀ a b, mix a b b = b by intro a b; unfold mix; ring]

lemma along_center (ha : fade δ (‖x‖^2) = 1) (hr : 0 < r) :
    AxisSlope F.model (x,r • (F.B.center x).val) := by
  have hx := fade_active F.pos (ha.symm ▸ one_pos : 0 < fade δ (‖x‖^2))
  let l : ℝ → Seat := fun t => (x,(r+t) • (F.B.center x).val)
  have hl : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have hs := (hasDerivAt_id' (0:ℝ)).const_add r
  have hd := (F.S.tip_deriv _).comp 0 hs
  rw [mul_one] at hd
  refine ⟨l,by simp [l],hl,_,(neg_neg_of_pos F.S.k_pos).ne,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds (by simpa using hr : 0 < r+0))]
    with t ht
  unfold l
  rw [comp_apply,F.axis_polar (by linarith [F.pos]) ht,ha,mix_right,comp_apply]

lemma across_center (hx : ‖x‖^2 < 2*δ) (ha : fade δ (‖x‖^2) < 1) (hr : 0 < r)
    (hb : r^2 ≤ 3*d) (ht : α+(r^2-‖x‖^2) ∈ Icc (α-d) (α+d)) :
    AxisSlope F.model (x,r • (F.B.center x).val) := by
  let u : ℝ → E 1 := fun t => (1+t) • x
  let l : ℝ → Seat := fun t => (u t,r • (F.B.center (u t)).val)
  have hu : ContDiffAt ℝ ∞ u 0 := by unfold u; fun_prop
  have h0 : u 0 = x := by simp [u]
  have hx' : ‖u 0‖^2 < 4*δ := by rw [h0]; linarith [F.pos]
  have hc := ((sphere_val_smooth _ _).comp _ (F.B.center_smooth _ hx')).contDiffAt.comp 0 hu
  have hl : ContDiffAt ℝ ∞ l 0 := hu.prodMk ((contDiffAt_const (c := r)).smul hc)
  have hn : 0 < ‖x‖^2 := lt_of_not_ge fun hh =>
    ha.ne (fade_small F.pos (hh.trans F.pos.le))
  obtain ⟨s,hs,hs'⟩ := stop_deriv F.pos x
  have hd := mix_deriv hs' (((grow_deriv x).const_sub (r^2)).const_add α)
    (hasDerivAt_const 0 (F.S.tip r))
  refine ⟨l,by simp [l,h0],hl,_,?_,hd.congr_of_eventuallyEq ?_⟩
  · simp only [add_zero,one_smul,mix,mul_zero,add_zero]
    apply ne_of_lt
    have hh := F.tip_above hb ht
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hh))
  filter_upwards [(hu.continuousAt.norm.pow 2).eventually (gt_mem_nhds hx')] with t ht'
  exact F.axis_polar ht' hr

end Saddle
end TwoLink.External.Morse.Cancellation
