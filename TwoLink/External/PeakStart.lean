module

public import TwoLink.External.Peak
public import TwoLink.External.PeakStartBand
public import TwoLink.External.PeakStartMeeting
public import TwoLink.External.MorseCancel01

/-!
# The initial peak of a connected nontrivial fibre

At a minimal critical-point count the two extreme indices are
already reduced. Sorting preserves that count. The last one-handle
and the first two-handle now give a peak with a transverse meeting
and nonseparating marked circles.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {x y : B.X} {ι : B.X → ℕ}
  {a b c : ℝ} {k l : ℕ}

theorem Reduced.peak (hr : H.Reduced ι) (hs : H.Sorted ι)
    (hn : H.events.Nontrivial) (C : B.Collar) : Nonempty H.Peak := by
  obtain ⟨A,D,h,h₁,h₂,hg⟩ := hr.buffered_stages hs hn C
  obtain ⟨c,hl,hu⟩ := exists_between hg
  have hl' : H.f A.x+A.d < c := by linarith [A.positive]
  have hu' : c < H.f D.x-D.d := by linarith [D.positive]
  have Y : Level 2 H.f c :=
    ⟨H.smooth,fun z hz => h.regular z (by rw [hz];exact ⟨hl'.le,hu'.le⟩)⟩
  obtain ⟨hT,hU⟩ := hr.nonseparating hs h h₁ h₂
  obtain ⟨T,U,m,hf,ht,hv⟩ := transverse_meeting h Y hl' hu' hT hU
  exact ⟨⟨A,D,h,c,hl,hu,Y,T,U,m,hf,ht,hv⟩⟩

theorem cancellation (B : FibreBody) : Merge.Cancellation B :=
  fun _ _ h => h.cancel01

theorem minimal_peak (G : B.Height) (C : B.Collar) (hk : IsPathConnected B.K)
    (hn : ∀ H : B.Height, H.events.Nontrivial) :
    ∃ H : B.Height, H.Minimal ∧ Nonempty H.Peak := by
  obtain ⟨H,ι,hm,hr,hs⟩ := G.minimal_ordered hk (cancellation B)
  exact ⟨H,hm,hr.peak hs (hn H) C⟩

end TwoLink.External.FibreBody.Height
