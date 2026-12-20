module

public import TwoLink.External.ConnectMarker
public import TwoLink.External.CurvePath
public import TwoLink.External.FibreParam
public import TwoLink.External.MorseBallCenter
public import TwoLink.External.MorseBallProfile
public import TwoLink.External.MorseHandleEnds
public import TwoLink.External.ParamStraight
public import TwoLink.External.Slicing
public import TwoLink.External.SpinParity
public import TwoLink.External.CurveExit
public import TwoLink.External.MorseBallRadial
public import TwoLink.External.MorseBall
public import TwoLink.External.CurveJoin
public import TwoLink.External.MorseOrderExtreme
public import TwoLink.External.ParamGraph
public import TwoLink.External.ParamSlice
public import TwoLink.External.CurveBanks
public import TwoLink.External.ConnectTube
public import TwoLink.External.CurveOrientation
public import TwoLink.External.CurveFacing
public import TwoLink.External.MorseStageCurve
public import TwoLink.External.MorsePassage
public import TwoLink.External.CurveTransverse
public import TwoLink.External.ConnectReady
public import TwoLink.External.CurveDisjoint
public import TwoLink.External.LevelOrient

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
