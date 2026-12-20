module

public import TwoLink.External.LevelMove
public import TwoLink.External.TrackScale

/-!
# The central track in an absolute height coordinate
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Window

open Set Function Filter Topology Manifold Metric Morse
open scoped Topology ContDiff Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (W : H.Window Y P)

def track : Track 2 H.f Y.Space (c-2*W.δ) (c+2*W.δ) := by
  apply Track.scale c W.δ W.pos W.move
  · exact fun q hq => W.move_local q (hq.trans (by norm_num))
  · exact fun q hq => W.move_value q (hq.trans (by norm_num))
  · intro q hq p hp he
    exact W.move_inj ((abs_lt.mpr hq.2).trans (by norm_num))
      ((abs_lt.mpr hp.2).trans (by norm_num)) he
  intro x hx
  have ht : |(H.f x-c)/W.δ| < 3 := by
    rw [abs_div,abs_of_pos W.pos,div_lt_iff₀ W.pos]
    linarith [W.pos]
  obtain ⟨u,hu⟩ := W.move_level (ht.trans (by norm_num : (3:ℝ) < 8))
    (x := x) (by rw [mul_div_cancel₀ _ W.pos.ne',add_sub_cancel])
  exact ⟨(u,_),ht,hu⟩

lemma track_go (u : Y.Space) (t : ℝ) :
    W.track.go (u,t) = W.move (u,(t-c)/W.δ) := rfl

lemma track_left (u : Y.Space) : W.track.go (u,c-2*W.δ) = W.move (u,-2) := by
  rw [W.track_go,show (c-2*W.δ-c)/W.δ = -2 from (div_eq_iff W.pos.ne').mpr (by ring)]

lemma track_right (u : Y.Space) : W.track.go (u,c+2*W.δ) = W.move (u,2) := by
  rw [W.track_go,show (c+2*W.δ-c)/W.δ = 2 from (div_eq_iff W.pos.ne').mpr (by ring)]

lemma track_center (u : Y.Space) : W.track.go (u,c) = Y.incl u := by
  rw [W.track_go,sub_self,zero_div,W.move_zero]

lemma track_regular (x : B.X) (hx : H.f x ∈ Icc (c-2*W.δ) (c+2*W.δ)) :
    ¬ Critical 3 H.f x :=
  W.clear _ (abs_lt.mpr ⟨by linarith [hx.1,W.pos],by linarith [hx.2,W.pos]⟩)

end TwoLink.External.FibreBody.Height.Window
