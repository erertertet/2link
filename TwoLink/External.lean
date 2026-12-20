module

public import TwoLink.External.MorseCancel12
public import TwoLink.External.PeakDescent
public import TwoLink.External.Slicing
public import TwoLink.External.SpinParity

/-!
# Supporting results for the direct proof

The prime quotient and its homology are proved in `TwoLink.Slice` and
its imports. The main geometric route uses `PeakDescent` and smooth
handle cancellation to resolve the meridian fibres. The statements
below record earlier deductions from stronger inputs.
-/

@[expose] public section

namespace TwoLink.External

open TwoLink.Algebra

variable {m : ℕ}

theorem slice_of_invariant_rings (rings : Published.Ordered.InvariantRings)
    (top : ComplementFacts) (cochran : CochranCriterion)
    (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L :=
  every_two_link_is_slice_of_expansion
    (Published.Ordered.okunSchreve_of_invariantRings rings) top cochran hm L

theorem concordance_of_round_position (rings : Published.Ordered.InvariantRings)
    (top : ComplementFacts) (cochran : CochranCriterion) (round : Polar.RoundPosition)
    (hm : 2 ≤ m) (L K : TwoLink m) : Concordant L K :=
  any_two_links_are_concordant_of_expansion
    (Published.Ordered.okunSchreve_of_invariantRings rings) top cochran
    (Polar.punctureAndGlue_of_round round) hm L K

/-- Place the inner ball in standard coordinates, cut the disks, and
glue the two collared cylinders. -/
theorem punctureAndGlue_of_inner_ball (ball : Polar.CommonBall) :
    PunctureAndGlue :=
  Polar.punctureAndGlue_of_round (Polar.roundPosition_of_commonBall ball)

end TwoLink.External
