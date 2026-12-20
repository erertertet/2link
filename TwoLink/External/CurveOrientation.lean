module

public import TwoLink.External.CurveSmooth

/-!
# Surface orientation by the signs of local parametrizations

The sign is locally constant along a local diffeomorphism and changes
under reparametrization by the sign of the Jacobian determinant.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Filter Topology Manifold
open scoped ContDiff Manifold

structure Orientation (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] where
  pos : (ℝ × ℝ → X) → ℝ × ℝ → Prop
  local_pos : ∀ f z, IsLocalDiffeomorphAt 𝓘(ℝ,ℝ × ℝ) (𝓡 2) ∞ f z →
    ∀ᶠ w in 𝓝 z, pos f w ↔ pos f z
  change : ∀ (f g : ℝ × ℝ → X) (h : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ),
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ × ℝ) (𝓡 2) ∞ f (h z) →
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ × ℝ) (𝓡 2) ∞ g z →
    ContDiffAt ℝ ∞ h z → g =ᶠ[𝓝 z] f ∘ h →
    (pos g z ↔ (pos f (h z) ↔ 0 < LinearMap.det (fderiv ℝ h z).toLinearMap))

end TwoLink.External.Curve
