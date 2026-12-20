module

public import TwoLink.External.RoundAcross
public import TwoLink.External.RoundStage
public import TwoLink.External.PeakSide
import TwoLink.External.TwistedIndex

/-!
# The two isolated stages inside the rounded window

The lower pole contributes an index-two stage and the upper pole an
index-one stage. All critical points inherited from the old height
lie outside this window. Each new stage comes with a marked passage
to the corresponding outer edge.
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

lemma round_events :
    T.roundHeight.events = T.site.t.transfer '' H.events ∪ {T.bottom,T.top} :=
  T.round_points

theorem round_count_le : T.roundHeight.events.ncard ≤ H.events.ncard + 2 := by
  rw [T.round_events]
  apply (ncard_union_le _ _).trans
  refine Nat.add_le_add T.roundEdit.count.le ?_
  have he : T.bottom ≠ T.top := fun h => T.gap.ne (congrArg T.roundEdit.f h)
  exact (ncard_pair he).le

lemma round_bottom_value : T.roundHeight.f T.bottom = c-T.W.δ/2 := T.bottom_height

lemma round_top_value : T.roundHeight.f T.top = c+T.W.δ/2 := T.top_height

lemma round_middle_only (z : T.site.result.X)
    (hz : T.roundHeight.f z ∈ Icc (c-2*T.W.δ) (c+2*T.W.δ))
    (hc : Critical 3 T.roundHeight.f z) : z = T.bottom ∨ z = T.top := by
  have hm : z ∈ T.roundHeight.events :=
    ⟨(T.roundHeight.mem z).mpr (by linarith [hz.2,T.W.hi,T.W.pos]),hc⟩
  rw [T.round_events] at hm
  rcases hm with ⟨x,hx,rfl⟩|h
  · have he : T.roundHeight.f (T.site.t.transfer x) = H.f x :=
      T.roundEdit.transfer (T.roundEdit.far_of_old hx)
    rw [he] at hz
    exact False.elim (T.W.track_regular x hz hx.2)
  exact h

theorem round_lower :
    ∃ D : Stage T.roundHeight.f 2 1, T.roundHeight.Upper D (c-2*T.W.δ) ∧
      T.roundHeight.f D.x+2*D.d < c ∧
      Across T.roundHeight.f (c-2*T.W.δ) (T.roundHeight.f D.x-D.d)
        (fun u => T.roundBand.e (T.W.move (T.Z.core u,-2))) D.footCircle := by
  obtain ⟨D,hD,hd,he⟩ := T.lower_stage
  have hv : T.roundHeight.f D.x = c-T.W.δ/2 := hD ▸ T.round_bottom_value
  have hp := T.W.pos
  refine ⟨D,⟨by linarith [T.W.hi],by linarith,?_⟩,by linarith,?_⟩
  · intro z hz hc
    have h := T.round_middle_only z ⟨hz.1,by linarith [hz.2]⟩ hc
    rw [hD]
    apply h.resolve_right
    intro he'
    have hh := hz.2
    rw [he',T.round_top_value] at hh
    linarith
  rw [hv,show D.footCircle = _ from funext he]
  exact T.round_below D.positive hd

theorem round_upper :
    ∃ A : Stage T.roundHeight.f 1 2, T.roundHeight.Lower A (c+2*T.W.δ) ∧
      c < T.roundHeight.f A.x-A.d ∧
      Across T.roundHeight.f (T.roundHeight.f A.x+A.d) (c+2*T.W.δ)
        A.waist (fun u => T.roundBand.e (T.W.move (T.Z.core u,2))) := by
  obtain ⟨A,hA,hd,he⟩ := T.upper_stage
  have hv : T.roundHeight.f A.x = c+T.W.δ/2 := hA ▸ T.round_top_value
  have hp := T.W.pos
  refine ⟨A,⟨by linarith [T.W.lo],by linarith,?_⟩,by linarith,?_⟩
  · intro z hz hc
    have h := T.round_middle_only z ⟨by linarith [hz.1],hz.2⟩ hc
    rw [hA]
    apply h.resolve_left
    intro he'
    have hh := hz.1
    rw [he',T.round_bottom_value] at hh
    linarith
  rw [hv,show A.waist = _ from funext he]
  exact T.round_above A.positive hd

end TwoLink.External.FibreBody.Height.Horizontal
