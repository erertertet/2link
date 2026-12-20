module

public import TwoLink.External.Slicing
public import TwoLink.External.VKExtension
public import TwoLink.External.SphereCochain
public import TwoLink.External.PolarDifferential
public import TwoLink.External.InnerBall
public import TwoLink.External.OSOre
public import TwoLink.External.DiskLinear
public import TwoLink.External.OSLeading
public import TwoLink.External.ComplementInverse
public import TwoLink.External.ComplementRadius
public import TwoLink.External.LocalDescent
public import TwoLink.External.LocalTransport
public import TwoLink.External.ComplementNormalTube
public import TwoLink.External.CircleAtlas
public import TwoLink.External.ComplementSecond
public import TwoLink.External.PunctureView
public import TwoLink.External.DiskLocal
public import TwoLink.External.OSTower
public import TwoLink.External.ComplementWinding
public import TwoLink.External.OSProduct
public import TwoLink.External.OSProjection
public import TwoLink.External.PunctureTrim
public import TwoLink.External.ComplementProduct
public import TwoLink.External.OSFlag
public import TwoLink.External.OSIterated
public import TwoLink.External.PunctureWidth
public import TwoLink.External.PunctureDepth
public import TwoLink.External.PunctureBody
public import TwoLink.External.OSProof
public import TwoLink.External.Complement

/-!
# Proofs and reductions for the five external inputs

The slicing route through the prime quotient uses no universality theorem.
The two results below expose the remaining ordered-ring construction
and the geometric normalization at the common inner ball. For a separate
decomposition of the topological inputs see `slice_of_prime_surgery`.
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
