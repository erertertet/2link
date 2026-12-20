module

public import TwoLink.External.TwistedHeight
public import TwoLink.External.MorseSorting

/-!
# Preservation of the complete labelled critical set for the twisted filling
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open Set Function Filter Topology Manifold Metric Morse SurgerySpace
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Site.Edit

variable {B : FibreBody} {H : B.Height} {P : B.Site} (A : P.Edit H)

include A in
lemma injective : InjOn P.t.transfer H.events := P.t.transfer_inj.mono
  (fun _ hx => P.far_old (A.far_of_old hx))

include A in
lemma recover {x : B.X} (hx : x ∈ H.events) : P.t.common.symm (P.t.transfer x) = x := by
  rw [P.t.transfer_eq (P.far_old (A.far_of_old hx)),P.t.undo_keep]

include A in
lemma count : (P.t.transfer '' H.events).ncard = H.events.ncard :=
  A.injective.ncard_image

end Site.Edit

namespace Height.Horizontal

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P) {ι : B.X → ℕ}

theorem twisted_events : T.twistedHeight.events = T.site.twisted.t.transfer '' H.events :=
  T.twisted_points

theorem twisted_count : T.twistedHeight.events.ncard = H.events.ncard := by
  rw [T.twisted_events]
  exact T.twistedEdit.count

lemma twisted_label (hi : H.Label ι) :
    T.twistedHeight.Label (ι ∘ T.site.twisted.t.common.symm) := by
  intro y hy
  rw [T.twisted_events] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨N,hn⟩ := hi x hx
  obtain ⟨M,hm,_⟩ := T.twistedEdit.transfer_normal hx N
  erw [comp_apply,T.twistedEdit.recover hx]
  exact ⟨M,hm.trans hn⟩

lemma twisted_sorted (hs : H.Sorted ι) :
    T.twistedHeight.Sorted (ι ∘ T.site.twisted.t.common.symm) := by
  intro x hx y hy
  rw [T.twisted_events] at hx hy
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  erw [comp_apply,comp_apply,T.twistedEdit.recover hv,T.twistedEdit.recover hw,
    T.twisted_transfer (T.site.twisted.far_old (T.twistedEdit.far_of_old hv)),
    T.twisted_transfer (T.site.twisted.far_old (T.twistedEdit.far_of_old hw))]
  exact hs _ hv _ hw

end Height.Horizontal
end TwoLink.External.FibreBody
