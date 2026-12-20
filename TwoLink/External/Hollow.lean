module

public import TwoLink.Ambient.Cobordism

/-!
# A round hole inside the five-ball
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Metric Set

structure Hollow where
  p : E 5
  r : ℝ
  small : ‖p‖ < 1/4
  pos : 0 < r
  bound : r < 1/4

namespace Hollow

variable (H : Hollow)

def region : Set (E 5) := closedBall (0 : E 5) 1 ∩ (ball H.p H.r)ᶜ

lemma mem_region {z : E 5} : z ∈ H.region ↔ ‖z‖ ≤ 1 ∧ H.r ≤ ‖z - H.p‖ := by
  simp [region,mem_closedBall,mem_ball,dist_eq_norm]

lemma compact : IsCompact H.region :=
  (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

end Hollow
end TwoLink.External
