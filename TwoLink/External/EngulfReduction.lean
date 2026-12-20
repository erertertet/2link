module

public import TwoLink.External.EngulfTilesFinish
public import TwoLink.External.EngulfCover
public import TwoLink.External.SurgeryConclusion

/-!
# From the local engulfing moves to a chart on the capped manifold

The cap construction supplies the connectivity and the vanishing second
homology. Only the moves in dimensions zero, one and two enter here.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Engulf

open Ambient CapEnds Uncap
open scoped Manifold ContDiff

variable {V : Cobordism (Sphere 4)} (C : Capped V)

theorem chart_of_plates (hp : AddPoint C.W) (ha : AddPlate 1 C.W)
    (hs : AddPlate 2 C.W) (x : C.W) : Nonempty (Patch C x) := by
  have := C.hausdorff
  have := C.compact
  have := C.simple
  have := C.smooth
  exact patch_of_cover (pairCover (engulfs_of_plates hp ha hs)) x

theorem capChart_of_plates (moves : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [IsManifold (𝓡 5) ∞ X]
    [SimplyConnectedSpace X] [Subsingleton (H₂ X)], AddPoint X ∧ AddPlate 1 X ∧ AddPlate 2 X) :
    CapChart := by
  intro W _
  let B := capped W
  have := B.hausdorff
  have := B.countable
  have := B.compact
  have := B.smooth
  have := B.simple
  have := B.h2
  obtain ⟨h₀,h₁,h₂⟩ := moves B.W
  exact ⟨SurgerySpace.pole 4,chart_of_plates B h₀ h₁ h₂ _⟩

end TwoLink.External.Engulf
