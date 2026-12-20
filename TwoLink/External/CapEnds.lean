module

public import TwoLink.Ambient.Cobordism
public import TwoLink.External.OpenImmersion

/-!
# Interface for the closed manifold obtained by capping both ends

The map from the old region extends across its collars. The incoming
cap is parametrized on all of Euclidean space, with radial coordinate
1/(1-t) on the overlap with the given collar. Both maps are local
diffeomorphisms onto open submanifolds.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds

open Ambient TopologicalSpace Topology Manifold
open scoped Manifold ContDiff

structure Capped (V : Cobordism (Sphere 4)) where
  W : Type
  [top : TopologicalSpace W]
  [atlas : ChartedSpace (E 5) W]
  hausdorff : T2Space W
  countable : SecondCountableTopology W
  compact : CompactSpace W
  smooth : IsManifold (𝓡 5) ∞ W
  simple : SimplyConnectedSpace W
  h2 : Subsingleton (H₂ W)
  O : Opens V.Y
  region : V.region ⊆ O
  keep : O → W
  cap : E 5 → W
  keepOpen : IsOpenEmbedding keep
  capOpen : IsOpenEmbedding cap
  keepLocal : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ keep
  capLocal : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ cap
  join : ∀ x : Sphere 4, ∀ t : ℝ, t < 1 → ∃ h : V.incoming.c (x,t) ∈ O,
    keep ⟨V.incoming.c (x,t),h⟩ = cap ((1-t)⁻¹ • x.val)
  outside : ∀ y : O, y.val ∈ V.region → ∀ z, keep y = cap z → 1 ≤ ‖z‖
  strict : ∀ y : O, y.val ∈ interior V.region → ∀ z, keep y = cap z → 1 < ‖z‖

attribute [instance] Capped.top Capped.atlas

end TwoLink.External.CapEnds
