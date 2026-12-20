module

public import TwoLink.External.Slicing
public import TwoLink.External.SingularChains
public import TwoLink.External.HurHorn
public import TwoLink.External.SphereTriangle
public import TwoLink.External.SingularClasses
public import TwoLink.External.HurSphere
public import TwoLink.External.HurSweep
public import TwoLink.External.GPCover
public import TwoLink.External.SphereNull
public import TwoLink.External.GPSmooth
public import TwoLink.External.HurPrism
public import TwoLink.External.SingularSubdivision
public import TwoLink.External.HurHopf
public import TwoLink.External.GPOutside
public import TwoLink.External.SingularSmall
public import TwoLink.External.SingularMV
public import TwoLink.External.FrameGerm
public import TwoLink.External.ThomOne
public import TwoLink.External.FrameRadius
public import TwoLink.External.OpenJoin
public import TwoLink.External.ThomPropagation
public import TwoLink.External.SmoothJoin
public import TwoLink.External.FrameCancel
public import TwoLink.External.ThomInitial
public import TwoLink.External.SingularCutProduct
public import TwoLink.External.GPEnd
public import TwoLink.External.SurgeryPolar
public import TwoLink.External.FrameStable
public import TwoLink.External.SurgeryChart
public import TwoLink.External.SurgeryManifold
public import TwoLink.External.SingularCut
public import TwoLink.External.SingularCutSwap
public import TwoLink.External.SurgeryRegion
public import TwoLink.External.FrameTransport
public import TwoLink.External.ThomBoundary
public import TwoLink.External.FrameAvoid
public import TwoLink.External.SurgeryFrame
public import TwoLink.External.SingularFinite
public import TwoLink.External.SingularFiniteCollar
public import TwoLink.External.SurgeryMark
public import TwoLink.External.DiagGlue
public import TwoLink.External.SingularLocalPatch
public import TwoLink.External.DiagPair
public import TwoLink.External.SurgeryCollar
public import TwoLink.External.DiagCharts
public import TwoLink.External.SingularLocalOrientation
public import TwoLink.External.FrameMatch
public import TwoLink.External.SurgeryGroup
public import TwoLink.External.DiagSign
public import TwoLink.External.DiagSlice
public import TwoLink.External.SingularCollar
public import TwoLink.External.SurgeryDomain
public import TwoLink.External.SingularLocalTop
public import TwoLink.External.DiagAlternating
public import TwoLink.External.SurgeryBody
public import TwoLink.External.FrameFit
public import TwoLink.External.SurgeryFilling
public import TwoLink.External.SingularCollarTube
public import TwoLink.External.SurgeryMiddle
public import TwoLink.External.CrossSym
public import TwoLink.External.SurgeryReduction
public import TwoLink.External.FrameBridge
public import TwoLink.External.SingularCapLift
public import TwoLink.External.CrossPair
public import TwoLink.External.SurgeryCircleGroup
public import TwoLink.External.CrossForm
public import TwoLink.External.FrameCircle
public import TwoLink.External.SingularCapFree
public import TwoLink.External.SurgeryLoop
public import TwoLink.External.FrameCircleOutside
public import TwoLink.External.SurgeryCircleStep
public import TwoLink.External.UncapChart
public import TwoLink.External.UncapCone
public import TwoLink.External.SurgeryFinite
public import TwoLink.External.CapEndsTopology
public import TwoLink.External.UncapSlice
public import TwoLink.External.ExteriorCore
public import TwoLink.External.CapEndsProof
public import TwoLink.External.ExteriorConnected

/-!
# Results on the external inputs

The prime quotient, its homology and the passage from slice disks to
concordance are proved in `TwoLink.Slice` and its imports. The remaining
geometric requirements for slicing are separated in `slice_of_prime_surgery`.
The earlier reductions below are kept for comparison.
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
