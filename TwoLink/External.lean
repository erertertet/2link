module

public import TwoLink.External.CurveDisjoint
public import TwoLink.External.CurveRibbon
public import TwoLink.External.CurveTransverse
public import TwoLink.External.CurveTwist
public import TwoLink.External.FibreObstruction
public import TwoLink.External.HorizontalTube
public import TwoLink.External.MorsePassageTrans
public import TwoLink.External.MorsePassageTwist
public import TwoLink.External.MorseSorting
public import TwoLink.External.MorseStageCurve
public import TwoLink.External.Slicing
public import TwoLink.External.SpinParity
public import TwoLink.External.CurveWrap
public import TwoLink.External.SiteConnected
public import TwoLink.External.TwistedIndex
public import TwoLink.External.MorseCancelCollar
public import TwoLink.External.RoundEdit
public import TwoLink.External.MorseMergeMinimum
public import TwoLink.External.MorseMergeLower
public import TwoLink.External.CurveCount
public import TwoLink.External.TwistedMotion
public import TwoLink.External.RoundNormal
public import TwoLink.External.CurveReduction
public import TwoLink.External.MorseCancelProduct
public import TwoLink.External.MorseCancelHighEnd
public import TwoLink.External.MorseMergeReduced
public import TwoLink.External.MorseCancelPair
public import TwoLink.External.TrackMotion
public import TwoLink.External.MorsePeakExistence
public import TwoLink.External.MorseCancelGlow
public import TwoLink.External.TwistedMovePatch
public import TwoLink.External.TwistedMove
public import TwoLink.External.BandCircle
public import TwoLink.External.BandInverse
public import TwoLink.External.MorseAcross
public import TwoLink.External.MorseCancelLowEnd
public import TwoLink.External.MorseCancel01
public import TwoLink.External.MorsePeakOnce
public import TwoLink.External.PeakStart
public import TwoLink.External.RoundBand
public import TwoLink.External.TrackScale

/-!
# Results on the external inputs

The prime quotient and its homology are proved in `TwoLink.Slice` and
its imports. The direct geometric proof in `SurgeryConclusion` takes
an initial filling and a chart on the capped manifold. The previous
deductions from stronger inputs remain available below.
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
