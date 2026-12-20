module

public import TwoLink.External.FrameExtend
public import TwoLink.External.SurgeryTransfer

/-!
# Circle surgery preserving an ambient stable framing

Use any prescribed open neighborhood of the embedded circle. Choosing
the twist of the tubular map compatibly with the original framing makes
one further stabilization sufficient on the whole surgered interior.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold FrameTube.Product FrameTube.Transition

variable {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ}

def inside (S : Set X) : TopologicalSpace.Opens X := ⟨interior S,isOpen_interior⟩

lemma Tube.undo_insert_polar {p q : ℕ} (T : Tube X p q) {z : Patch q p} (hz : z.2 ≠ 0) :
    T.common.symm (T.insert z) = T.map (flip z) := by
  let x : T.old := ⟨T.map (flip z),T.map_mem_old.mpr (flip_nonzero hz)⟩
  have h : T.insert z = T.keep x := (T.keep_eq_insert.mpr ⟨hz,rfl⟩).symm
  rw [h,T.undo_keep]

variable [ChartedSpace (E 5) X] [IsManifold (𝓡 5) ∞ X] {S : Set X}

/-- The matching condition is imposed on the old circle, but it
controls the stable frame throughout the new three-sphere patch. -/
theorem Tube.stable_of_matched (T : Tube X 1 3) (hf : T.Smooth 5)
    (hs : ∀ z, T.map z ∈ S) (R : StableOn (inside S) k)
    (h : Matched (R.along (f := T.map) (IsSmoothEmbedding.contMDiff hf) (T.map_interior hs))) :
    letI := T.atlas rfl
    Nonempty (StableOn (inside (T.region S)) (k+1)) := by
  let _ := T.atlas (n := 5) rfl
  have := T.manifold hf rfl
  exact circle_extension R hf (T.map_interior hs) h T.insert_open (T.insert_local hf rfl)
    (fun _ hz => T.undo_insert_polar hz) (T.undo_interior hs) (fun _ => T.undo_local hf rfl)

/-- The tube may be required to lie in an arbitrary open subset of
the region. In particular it may avoid all the given filling disks. -/
theorem stable_circle_surgery (R : StableOn (inside S) k)
    {f : Sphere 1 → X} (hf : IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ f)
    {W : Set X} (ho : IsOpen W) (hsub : W ⊆ S) (hu : ∀ x, f x ∈ W) :
    ∃ T : Tube X 1 3, T.Smooth 5 ∧ (∀ x, T.core x = f x) ∧ (∀ z, T.map z ∈ W) ∧
      letI := T.atlas rfl
      Nonempty (StableOn (inside (T.region S)) (k+1)) := by
  obtain ⟨e,he,hw,hc,hfit⟩ := R.matched_tube hf ho (interior_maximal hsub ho) hu
  let T := neighborhood (p := 1) (q := 3) (n := 5) (f := e) rfl he
  exact ⟨T,he,hc,hw,T.stable_of_matched he (fun z => hsub (hw z)) R hfit⟩

end TwoLink.External.SurgerySpace
