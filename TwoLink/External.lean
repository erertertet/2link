module

public import TwoLink.External.EngulfConclusion
public import TwoLink.External.MeridianRegular
public import TwoLink.External.MorseDistinct
public import TwoLink.External.MorseFlowLocal
public import TwoLink.External.SardManifold
public import TwoLink.External.Slicing
public import TwoLink.External.MorseFlowStep
public import TwoLink.External.MorseFlow
public import TwoLink.External.SpinRoot
public import TwoLink.External.SpinTwice
public import TwoLink.External.FibreInitial
public import TwoLink.External.SpinDichotomy
public import TwoLink.External.MorseLemma
public import TwoLink.External.MorseFlowRelative
public import TwoLink.External.FibreSurgery
public import TwoLink.External.FibreUniform
public import TwoLink.External.SpinSite
public import TwoLink.External.SpinFibre
public import TwoLink.External.MorseHandle
public import TwoLink.External.FibreMatch
public import TwoLink.External.MorseRim
public import TwoLink.External.MorseLevelProduct
public import TwoLink.External.FibreStable
public import TwoLink.External.SpinProduct
public import TwoLink.External.MorseRimTop
public import TwoLink.External.FibreResult
public import TwoLink.External.SpinCharacter
public import TwoLink.External.ConnectComponents
public import TwoLink.External.MorseHandleFace
public import TwoLink.External.FibreStep
public import TwoLink.External.MorseHandleSurgery
public import TwoLink.External.SpinParity
public import TwoLink.External.MorseHandleEnds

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
