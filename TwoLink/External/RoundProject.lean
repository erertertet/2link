module

public import TwoLink.External.RoundStretch
public import TwoLink.External.RoundNormal
public import TwoLink.External.BandInverse

/-!
# Pulling the rounded replacement back to the original surface band

The projection uses the stretched polar exchange on the inserted tube
and the ordinary inverse transfer on the exterior. It preserves height,
including on the rounded core.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Round
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

open Classical in
def project (y : T.site.result.X) : B.X :=
  if h : ∃ z, T.site.t.insert z = y then T.site.t.map (stretch h.choose)
  else T.site.t.common.symm y

lemma project_insert (z : Patch 1 1) :
    T.project (T.site.t.insert z) = T.site.t.map (stretch z) := by
  have h : ∃ u, T.site.t.insert u = T.site.t.insert z := ⟨z,rfl⟩
  erw [project,dite_eq_left h,T.site.t.insert_open.injective h.choose_spec]

lemma project_transfer {x : B.X} (hx : x ∈ T.site.far) :
    T.project (T.site.t.transfer x) = x := by
  have ho := T.site.far_old hx
  by_cases h : ∃ z, T.site.t.insert z = T.site.t.transfer x
  · obtain ⟨z,hz⟩ := h
    rw [← hz,T.project_insert]
    rw [T.site.t.transfer_eq ho,eq_comm,T.site.t.keep_eq_insert] at hz
    have he : x = T.site.t.map (SurgerySpace.flip z) := hz.2
    rw [he,T.site.far_map,norm_flip] at hx
    rw [stretch_far hx.le,← he]
  erw [project,dite_eq_right h,T.site.t.transfer_eq ho,T.site.t.undo_keep]

lemma stretch_height {z : Patch 1 1} (hz : ‖z.2‖ < 2) :
    H.f (T.site.t.map (stretch z)) = T.g z := by
  have hr : radius z.2 < 2 := high (norm_nonneg _) hz
  rw [T.near _ (by rw [stretch_norm];linarith),g]
  change c + T.W.δ * (Spin.plane (radius z.2 • z.1.val)).im = _
  rw [map_smul,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rfl

lemma project_value (y : T.site.result.X) : H.f (T.project y) = T.roundHeight.f y := by
  change H.f _ = T.roundEdit.f y
  rcases T.site.cases_result y with ⟨x,hx,rfl⟩|⟨z,hz,rfl⟩
  · rw [T.project_transfer hx,T.roundEdit.transfer hx]
  rw [T.project_insert,T.stretch_height hz,T.roundEdit.insert hz]
  rfl

lemma bound_patch {z : Patch 1 1} (hz : ‖z.2‖ ≤ 3) :
    |H.f (T.site.t.map z)-c| ≤ T.W.δ*‖z.2‖ := by
  rw [T.near _ hz,add_sub_cancel_left,abs_mul,abs_of_pos T.W.pos]
  exact mul_le_mul_of_nonneg_left (Spin.im_le _) T.W.pos.le

lemma bound_core (a : Sphere 1) :
    |T.roundHeight.f (T.site.t.insert (a,0))-c| ≤ T.W.δ/2 := by
  erw [← T.project_value,T.project_insert]
  have h : ‖(stretch (a,0)).2‖ = 1/2 := (stretch_norm _).trans radius_zero
  have h₁ := T.bound_patch (z := stretch (a,0)) (by rw [h];norm_num)
  rw [h] at h₁
  linarith

lemma lift_far {x : B.X} (hx : T.W.δ < |H.f x-c|) : x ∈ T.site.far := by
  rintro ⟨z,⟨_,hz⟩,rfl⟩
  have hn := mem_closedBall_zero_iff.mp hz
  exact hx.not_ge ((T.bound_patch (z := z) (by linarith)).trans
    (mul_le_of_le_one_right T.W.pos.le hn))

lemma lift_radius {z : Patch 1 1} (hz : ‖z.2‖ ≤ 1)
    (hx : T.W.δ/2 < |H.f (T.site.t.map z)-c|) : 1/2 < ‖z.2‖ := by
  have h := hx.trans_le (T.bound_patch (z := z) (by linarith))
  exact (mul_lt_mul_iff_right₀ T.W.pos).mp (by linarith)

lemma project_full (x : B.X) (hx : T.W.δ/2 < |H.f x-c|) :
    ∃ y, T.W.δ/2 < |T.roundHeight.f y-c| ∧ T.project y = x := by
  suffices h : ∃ y, T.project y = x by
    obtain ⟨y,he⟩ := h
    exact ⟨y,by rwa [← T.project_value,he],he⟩
  by_cases h : x ∈ T.site.far
  · exact ⟨_,T.project_transfer h⟩
  obtain ⟨z,⟨_,hz⟩,rfl⟩ := not_not.mp h
  obtain ⟨u,_,hu⟩ := stretch_full (T.lift_radius (mem_closedBall_zero_iff.mp hz) hx)
  exact ⟨_,(T.project_insert u).trans (congrArg _ hu)⟩



lemma project_delete {z : Patch 1 1} (h : T.W.δ/2 < |T.roundHeight.f (T.site.t.insert z)-c|) :
    z.2 ≠ 0 := by
  intro he
  have hz : z = (z.1,0) := Prod.ext rfl he
  rw [hz] at h
  exact h.not_ge (T.bound_core _)

lemma project_agree {x : B.X} (hx : x ∈ T.site.far) {z : Patch 1 1}
    (he : T.project (T.site.t.transfer x) = T.project (T.site.t.insert z)) :
    T.site.t.transfer x = T.site.t.insert z := by
  rw [T.project_transfer hx,T.project_insert] at he
  rw [he,T.site.far_map,stretch_norm] at hx
  have hp := radius_gt hx
  have hz : z.2 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [he,stretch_far hp.le,T.site.t.transfer_map (flip_nonzero hz),flip_flip hz]

lemma project_inj : InjOn T.project
    (T.roundHeight.f ⁻¹' {t | T.W.δ/2 < |t-c|}) := by
  intro x hx y hy he
  rcases T.site.cases_result x with ⟨x,hx',rfl⟩|⟨z,_,rfl⟩ <;>
    rcases T.site.cases_result y with ⟨y,hy',rfl⟩|⟨v,_,rfl⟩
  · rw [T.project_transfer hx',T.project_transfer hy'] at he
    rw [he]
  · exact T.project_agree hx' he
  · exact (T.project_agree hy' he.symm).symm
  rw [T.project_insert,T.project_insert] at he
  exact congrArg T.site.t.insert
    (stretch_inj (T.project_delete hx) (T.project_delete hy) (T.site.t.emb.injective he))

lemma project_local_insert {z : Patch 1 1} (hz : z.2 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T.project (T.site.t.insert z) := by
  have hi := T.site.t.insert_local T.site.smooth rfl z
  have hu := hi.localInverse_isLocalDiffeomorphAt
  have hs : IsLocalDiffeomorphAt (Model 1 1) (𝓡 3) ∞ (T.site.t.map ∘ stretch)
      (hi.localInverse (T.site.t.insert z)) := by
    erw [(Change.of_local hi).other]
    exact (stretch_local hz).comp _ _ (T.map_local _)
  apply Curve.local_congr (hu.comp _ _ hs)
  filter_upwards [hi.localInverse_eventuallyEq_right] with y he
  exact (congrArg T.project he.symm).trans (T.project_insert _)

lemma project_local_transfer {x : B.X} (hx : x ∈ T.site.far) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T.project (T.site.t.transfer x) := by
  have hi := T.site.t.transfer_local T.site.smooth rfl (T.site.far_old hx)
  apply Curve.local_congr hi.localInverse_isLocalDiffeomorphAt
  filter_upwards [hi.localInverse_eventuallyEq_right,
    (Change.of_local hi).symm.tends.eventually (T.site.far_open.mem_nhds hx)] with y he hy
  exact (congrArg T.project he.symm).trans (T.project_transfer hy)

theorem project_local (y : T.site.result.X) (hy : T.W.δ/2 < |T.roundHeight.f y-c|) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T.project y := by
  rcases T.site.cases_result y with ⟨x,hx,rfl⟩|⟨z,_,rfl⟩
  · exact T.project_local_transfer hx
  exact T.project_local_insert (T.project_delete hy)

end TwoLink.External.FibreBody.Height.Horizontal
