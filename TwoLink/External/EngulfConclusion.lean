module

public import TwoLink.External.EngulfReduction
public import TwoLink.External.EngulfSweepFinish

/-!
# The final Euclidean chart and extraction of a slice

The compact capped manifold supplied by the surgery argument has
a chart off a point of its outgoing end. This removes the chart
hypothesis from the reduction to the initial marked filling.
-/

@[expose] public section

namespace TwoLink.External

theorem capChart : CapChart :=
  Engulf.capChart_of_plates (fun _ _ _ _ _ _ _ _ _ =>
    ⟨Engulf.add_point,Engulf.add_edge,Engulf.add_square⟩)

theorem InitialFilling.smoothlySlice {m : ℕ} {L : TwoLink m}
    (v : InitialFilling L) (hm : 2 ≤ m) : SmoothlySlice L :=
  v.slice hm capChart

end TwoLink.External

namespace TwoLink

open External

theorem every_two_link_is_slice_of_initial
    (initial : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, Nonempty (InitialFilling L))
    {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L :=
  every_two_link_is_slice_of_filling initial capChart hm L

theorem any_two_links_are_concordant_of_initial
    (initial : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, Nonempty (InitialFilling L))
    {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) : Concordant L K :=
  any_two_links_are_concordant_of_filling initial capChart hm L K

end TwoLink
