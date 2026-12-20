module

public import TwoLink.External.SurgeryTransfer
public import TwoLink.External.FrameAvoid

/-!
# Preservation of stable tangent data by sphere surgery
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Tube

open Set FrameTube
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (E 5) X] [IsManifold (𝓡 5) ∞ X]
    (T : Tube X 2 2) (hf : T.Smooth 5)

include hf in
theorem framed {S : Set X} (hs : ∀ z, T.map z ∈ S) (h : FramedOn (interior S)) :
    letI := T.atlas rfl
    FramedOn (interior (T.region S)) := by
  let _ := T.atlas (n := 5) rfl
  have := T.manifold hf rfl
  apply FramedOn.across_tube _ T.insert_open (T.insert_local hf rfl)
    (fun z => T.insert_interior z)
  exact h.pull (T.undo_interior hs) (fun _ hy => T.undo_local hf rfl hy.2)

end TwoLink.External.SurgerySpace.Tube
