module

public import TwoLink.External.HollowSimple
public import TwoLink.External.FrameCircle

/-!
# The standard frame on the hollow ball
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold SurgerySpace FrameTube FrameTube.Product

namespace FrameTube.Stable

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The pullback of the standard frame of Euclidean space. -/
def euclidean (I : ModelWithCorners ℝ A H) (f : M → E 5) (k : ℕ) : Stable I f k := by
  let e : E (5+k) ≃L[ℝ] (E 5 × E k) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let b (x : M) := e.trans ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ (E k)))
  refine ⟨b,fun p x _ => ?_⟩
  apply (contMDiffAt_const (c := e.toContinuousLinearMap)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  apply ContinuousLinearMap.ext
  intro v
  have he : coord p (f z) = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).toContinuousLinearMap := by
    change mvfderiv (𝓡 5) id (f z) = _
    rw [mvfderiv_eq_fderiv,fderiv_id]
    rfl
  simp [stabilizedCoord,he,b]

end FrameTube.Stable

def Hollow.stable (H : Hollow) : StableOn (inside H.region) 0 :=
  Stable.euclidean _ _ _

end TwoLink.External
