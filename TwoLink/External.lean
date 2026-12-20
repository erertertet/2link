module

public import TwoLink.External.Slicing
public import TwoLink.External.SurgeryConclusion
public import TwoLink.External.EngulfCover
public import TwoLink.External.MilnorCover
public import TwoLink.External.HigherHurCycle
public import TwoLink.External.SardChart
public import TwoLink.External.MilnorResolution
public import TwoLink.External.Sard
public import TwoLink.External.HigherHurSphere
public import TwoLink.External.EngulfShift
public import TwoLink.External.MilnorHomology
public import TwoLink.External.HigherHurDisk
public import TwoLink.External.SardManifold
public import TwoLink.External.EngulfCutoff
public import TwoLink.External.EngulfPush
public import TwoLink.External.RelativeBall
public import TwoLink.External.MilnorInterleave
public import TwoLink.External.SardFiber
public import TwoLink.External.EngulfThin
public import TwoLink.External.MeridianAttach
public import TwoLink.External.SardAt
public import TwoLink.External.MilnorMeridian
public import TwoLink.External.EngulfLattice
public import TwoLink.External.MilnorClassify
public import TwoLink.External.MeridianGroup
public import TwoLink.External.EngulfTransverse
public import TwoLink.External.MeridianBall
public import TwoLink.External.EngulfDiagram
public import TwoLink.External.EngulfBall
public import TwoLink.External.MeridianExtend
public import TwoLink.External.EngulfCompose
public import TwoLink.External.RegularLevel
public import TwoLink.External.MeridianPerturb
public import TwoLink.External.RegularNormalize
public import TwoLink.External.SmoothProductTube
public import TwoLink.External.MeridianTrace
public import TwoLink.External.MeridianTraceTube
public import TwoLink.External.EngulfSweepBox
public import TwoLink.External.EngulfTilesGrow
public import TwoLink.External.EngulfReduction
public import TwoLink.External.MeridianTraceAtlas
public import TwoLink.External.EngulfSweepMotion
public import TwoLink.External.EngulfSweepPoint
public import TwoLink.External.EngulfSweepArc
public import TwoLink.External.EngulfHomSide
public import TwoLink.External.HollowFrame
public import TwoLink.External.MeridianHollow
public import TwoLink.External.MeridianState
public import TwoLink.External.EngulfHomSmooth
public import TwoLink.External.EngulfSweepSheet
public import TwoLink.External.MeridianSurgery
public import TwoLink.External.EngulfHomotopy
public import TwoLink.External.EngulfSweepMove
public import TwoLink.External.MorsePerturb
public import TwoLink.External.EngulfSweepCover
public import TwoLink.External.EngulfConclusion
public import TwoLink.External.MorseDistinct
public import TwoLink.External.MorseFlowLocal
public import TwoLink.External.NormalShift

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
