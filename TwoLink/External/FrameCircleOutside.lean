module

public import TwoLink.External.FrameCircle
public import TwoLink.External.FrameAvoid
public import TwoLink.External.SurgeryFilling

/-!
# Circle representatives in the exterior of a filling

The general position homotopy stays in the exterior, and the entire
tube avoids the given disks. The resulting framing is available for
additional circle surgeries or for the subsequent sphere surgeries.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Ambient FrameTube FrameTube.Product

variable {k : ℕ}

theorem FrameTube.Product.StableOn.framedOn {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y] {U : TopologicalSpace.Opens Y}
    (R : StableOn U k) : FramedOn (U : Set Y) :=
  fun _ hf hu => ⟨k,⟨R.along hf hu⟩⟩

namespace SurgerySpace

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : Ambient.Link (Sphere 4) m} {V : Cobordism (Sphere 4)} (F : V.Filling L)

/-- The core represents the original free homotopy class. -/
theorem circle_outside (R : StableOn (inside V.region) k) (f : C(Sphere 1,F.Outside)) :
    ∃ (D : Site V 1 3) (_ : D.Avoids F) (g : C(Sphere 1,F.Outside)),
      g.Homotopic f ∧ (∀ x, (g x).val.val = D.t.core x) ∧
      Nonempty (StableOn (inside (D.t.region V.region)) (k+1)) := by
  obtain ⟨g,hh,hg,hi⟩ := GP.circle_outside F f
  have hm (x) : GP.forget F g x ∈ interior V.region ∩ GP.clear F :=
    ⟨hi x,(GP.outside_iff F).mpr (g x).property⟩
  obtain ⟨T,hs,hc,hu,hr⟩ := stable_circle_surgery R hg
    (isOpen_interior.inter (GP.clear_open F)) (inter_subset_left.trans interior_subset) hm
  let D : Site V 1 3 := ⟨T,hs,rfl,by decide,fun z => interior_subset (hu z).1⟩
  have ha : D.Avoids F := fun z => (GP.outside_iff F).mp (hu z).2
  exact ⟨D,ha,g,hh,fun x => (hc x).symm,hr⟩

end SurgerySpace

end TwoLink.External
