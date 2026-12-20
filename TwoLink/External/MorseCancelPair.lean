module

public import TwoLink.External.MorseCancelData
public import TwoLink.External.MorseStageCurve
public import TwoLink.External.MorseMergePair

/-!
# Local cancellation at a single transverse intersection

The choice of the two end shifts depends only on the stages.
This leaves the passage in between available for perturbations.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Stage

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ}

def Cancel12 (A : Stage f 1 2) (D : Stage f 2 1) : Prop :=
  ∃ (L : EndShift 3 f (f A.x+A.d)) (R : EndShift 3 f (f D.x-D.d)),
    ∀ P : Passage A.B D.A L R,
      (A.beltCurve.push P.e).Transverse D.attachCurve →
      (∃! z, z ∈ (A.beltCurve.push P.e).trace ∩ D.attachCurve.trace) →
      Nonempty (Replacement f (f A.x-A.d) (f D.x+D.d))

end TwoLink.External.Morse.Stage
