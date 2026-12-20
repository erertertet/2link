module

public import TwoLink.External.TwistedMoveBand
public import TwoLink.External.TwistedMovePatch

/-!
# Product coordinates through the replacement core

On the annular part of the band we use the smooth map into the inserted
tube. Outside the annulus we use the transfer of the original product.
On their overlap they coincide wherever the phase correction is trivial.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Twisted
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

open Classical in
def travel (q : Y.Space × ℝ) : T.site.twisted.result.X :=
  if h : ∃ z, T.band z = q then T.site.twisted.t.insert (incoming h.choose)
  else T.site.twisted.t.transfer (T.W.move q)

lemma travel_band (z : Patch 1 1) :
    T.travel (T.band z) = T.site.twisted.t.insert (incoming z) := by
  have h : ∃ u, T.band u = T.band z := ⟨z,rfl⟩
  erw [travel,dite_eq_left h,T.band_inj h.choose_spec]

lemma travel_off {q : Y.Space × ℝ} (ho : q.1 ∉ range T.Z.map) :
    T.travel q = T.site.twisted.t.transfer (T.W.move q) :=
  dite_eq_right (mt (T.band_range q).mp ho)

lemma travel_shift {z : Patch 1 1} (hz : z.2 ≠ 0) :
    T.travel (T.band z) = T.site.twisted.t.transfer (T.map (shift z)) := by
  let u := Spin.turnDiffeo.symm (shift z)
  have he : Spin.turn u = shift z := Spin.turnDiffeo.apply_symm_apply _
  have hu : u.2 ≠ 0 := norm_ne_zero_iff.mp (by
    rw [← Spin.turn_norm,he];exact norm_ne_zero_iff.mpr hz)
  have hm : T.map (shift z) = T.site.twisted.t.map u := congrArg T.map he.symm
  rw [T.travel_band,hm,T.site.twisted.t.transfer_map hu,incoming_flip hz]

lemma travel_value_band (z : Patch 1 1) :
    T.twistedHeight.f (T.travel (T.band z)) = c + T.time (T.band z).2 := by
  by_cases hz : z.2 = 0
  · have hi : ‖(incoming z).2‖ < 2 := by rw [incoming_norm,hz,norm_zero];norm_num
    rw [T.travel_band]
    change T.twistedEdit.f _ = _
    rw [T.twistedEdit.insert hi]
    change c + T.W.δ*(Spin.plane (Spin.turn (incoming z)).2).im =
      c + T.time (Spin.plane z.2).im
    rw [incoming_snd,T.time_near (by simp [hz])]
  rw [T.travel_shift hz,T.twisted_transfer ((T.old_band (z := shift z)).mpr hz),T.map_height]
  rfl

lemma travel_value (q : Y.Space × ℝ) (hq : |q.2| < 3) :
    T.twistedHeight.f (T.travel q) = c + T.W.δ*q.2 := by
  by_cases h : q ∈ range T.band
  · obtain ⟨z,rfl⟩ := h
    rw [T.travel_value_band,T.time_near hq.le]
  have hh : |q.2| < 8 := by linarith
  have ho := mt (T.band_range q).mpr h
  rw [T.travel_off ho,T.twisted_transfer (T.old_off hh ho),T.W.move_value _ hh]

lemma travel_initial {q : Y.Space × ℝ} (hl : -3 < q.2) (hu : q.2 < -1) :
    T.travel q = T.site.twisted.t.transfer (T.W.move q) := by
  by_cases h : q ∈ range T.band
  · obtain ⟨z,rfl⟩ := h
    have hz : z.2 ≠ 0 := by
      intro he
      norm_num [band_eq,he] at hu
    rw [T.travel_shift hz,shift_eq (factor_low hu.le),T.move_band _ (by rw [abs_le];constructor <;> linarith)]
  exact T.travel_off (mt (T.band_range q).mpr h)

lemma travel_far {q : Y.Space × ℝ} (hq : |q.2| < 3)
    (ho : q.1 ∉ T.Z.map '' (univ ×ˢ Icc (-|T.s|) |T.s|)) :
    T.travel q = T.site.twisted.t.transfer (T.W.move q) := by
  by_cases h : q ∈ range T.band
  · obtain ⟨z,rfl⟩ := h
    have hp : 1 ≤ |(Spin.plane z.2).re| := by
      by_contra! hl
      apply ho
      exact ⟨(z.1,T.s*(Spin.plane z.2).re),⟨mem_univ _,abs_le.mp (by
        rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hl.le)⟩,rfl⟩
    have hz : z.2 ≠ 0 := fun he => by norm_num [he] at hp
    rw [T.travel_shift hz,shift_eq (factor_far hp),T.move_band _ hq.le]
  exact T.travel_off (mt (T.band_range q).mpr h)

lemma travel_local_band (z : Patch 1 1) :
    IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ T.travel (T.band z) := by
  have hi : IsLocalDiffeomorph (Model 1 1) (𝓡 3) ∞ T.site.twisted.t.insert :=
    T.site.twisted.t.insert_local T.site.twisted.smooth rfl
  have h := T.band_local z
  have hg := h.localInverse_isLocalDiffeomorphAt.comp _ _
    (incoming.isLocalDiffeomorph _)
  apply Curve.local_congr (hg.comp _ _ (hi _))
  filter_upwards [h.localInverse_eventuallyEq_right] with q hq
  exact (congrArg T.travel hq.symm).trans (T.travel_band _)

lemma travel_local (q : Y.Space × ℝ) (hq : |q.2| < 3) :
    IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ T.travel q := by
  by_cases h : q ∈ range T.band
  · obtain ⟨z,rfl⟩ := h
    exact T.travel_local_band z
  have hh : |q.2| < 8 := by linarith
  have ho := mt (T.band_range q).mpr h
  have hf : IsCompact (T.Z.map '' (univ ×ˢ Icc (-|T.s|) |T.s|)) :=
    (isCompact_univ.prod isCompact_Icc).image T.Z.emb.continuous
  have hn : q.1 ∉ T.Z.map '' (univ ×ˢ Icc (-|T.s|) |T.s|) :=
    fun h' => ho (image_subset_range _ _ h')
  have ht := T.site.twisted.t.transfer_local T.site.twisted.smooth rfl (T.old_off hh ho)
  apply Curve.local_congr ((T.W.move_local _ hh).comp _ _ ht)
  filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hq),
    continuousAt_fst.eventually (hf.isClosed.isOpen_compl.mem_nhds hn)] with p hp hp'
  exact T.travel_far hp hp'

end TwoLink.External.FibreBody.Height.Horizontal
