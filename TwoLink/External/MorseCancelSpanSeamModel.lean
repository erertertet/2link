module

public import TwoLink.External.MorseCancelSpanSeam

/-!
# Uniform formula for the saddle near its top face

The final ramp already has value one when the positive square
reaches the stage radius. This gives a common interval of heights
for every angular direction and every signed coordinate.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Saddle

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold Hyperbola SurgerySpace

variable {α d β e δ t v : ℝ} (F : Saddle α d β e δ)
  {x : E 1} {y : E 2}

lemma face_times : ∀ᶠ t in 𝓝 (α+d), α < t ∧ F.J.w (t-α) = 1 := by
  have hc : Tendsto (fun t : ℝ => t-α) (𝓝 (α+d)) (𝓝 d) := by
    have h : ContinuousAt (fun t : ℝ => t-α) (α+d) := continuousAt_id.sub continuousAt_const
    simpa only [add_sub_cancel_left] using h.tendsto
  exact (lt_mem_nhds (lt_add_of_pos_right _ F.S.d_pos)).and (hc.eventually (F.J.right d le_rfl))

lemma face_polar (ht : α < t ∧ F.J.w (t-α) = 1)
    (hy : ‖y‖^2 = ‖x‖^2 + d) :
    F.model (x,Axis.radial y (t-(α+d))) =
      mix (fade δ (‖x‖^2)) t
        (F.edge t (Real.sqrt (t-α+‖x‖^2)) (F.B.sq x (unit y))) := by
  have hp : 0 < ‖y‖ := by nlinarith [F.S.d_pos,sq_nonneg ‖x‖,norm_nonneg y]
  have he : y = ‖y‖ • (unit y).val := by
    rw [unit_val (norm_ne_zero_iff.mp hp.ne'),smul_inv_smul₀ hp.ne']
  have hh : 0 < t-α+‖x‖^2 := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.1) (sq_nonneg _)
  have hw : F.J.w (t-α+‖x‖^2) = 1 := le_antisymm (F.J.bound _).2
    (ht.2.symm.trans_le (F.J.mono (le_add_of_nonneg_right (sq_nonneg _))))
  rw [Axis.radial_scale (norm_eq_of_mem_sphere _) hp he,hy,
    show ‖x‖^2+d+(t-(α+d)) = t-α+‖x‖^2 by ring,
    F.model_polar _ _ (Real.sqrt_pos_of_pos hh)]
  simp only [polar,Real.sq_sqrt hh.le,add_sub_cancel_right,add_sub_cancel,hw,mix_right]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 2) Y] {T : Stripe Y} {z : Y}

lemma face_model (ht : α < t ∧ F.J.w (t-α) = 1)
    (hy : ‖y‖^2 = ‖x‖^2 + d) (R : T.Radius δ)
    (hz : z ∈ T.patch ↔ ‖x‖ < limit T.d)
    (hd : z ∈ T.patch → T.draw x (unit y) = z)
    (hv : z ∈ T.patch → F.B.sq x (unit y) = v) :
    F.model (x,Axis.radial y (t-(α+d))) =
      mix (fade δ (T.square δ z)) t (mix (fade δ v) (F.S.hill t)
        (F.S.tip (Real.sqrt (t-α+T.square δ z)*(1-v)))) := by
  rw [F.face_polar ht hy]
  have hr (h : z ∈ T.patch) : T.read z = x :=
    (congrArg T.read (hd h).symm).trans (T.read_draw (hz.mp h) _)
  rcases lt_or_ge (‖x‖^2) (2*δ) with hx | hx
  · have h := hz.mpr (R.small_norm (by linarith [R.positive]))
    have hs : T.square δ z = ‖x‖^2 :=
      (congrArg (T.square δ) (hd h).symm).trans (R.square_draw hx.le _)
    rw [hs,hv h,edge]
  have hs : 2*δ ≤ T.square δ z := by
    by_contra! ha
    obtain ⟨hm,hh,_⟩ := R.square_small ha
    rw [hr hm] at hh
    exact hx.not_gt hh
  rw [fade_big F.pos hx,fade_big F.pos hs,mix_left,mix_left]

lemma swap_off {z : E 2 × E 1} (hh : |height z| ≤ 2*d) (hw : d^2 < width z) :
    1-F.model z.swap = (1-α)+height z := by
  have he : height z.swap = -height z := by simp only [height,Prod.fst_swap,Prod.snd_swap]; ring
  have hm : width z.swap = width z := by simp only [width,Prod.fst_swap,Prod.snd_swap]; ring
  rw [F.off_box (by rw [he,abs_neg]; exact hh) (by rw [hm]; exact hw),he]
  ring

end TwoLink.External.Morse.Cancellation.Saddle
