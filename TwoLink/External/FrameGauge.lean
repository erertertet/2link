module

public import TwoLink.External.FrameMatch
public import TwoLink.External.FrameRadius
public import TwoLink.External.FrameTransport

/-!
# Applying a prescribed normal twist to a product tube

The product parametrization changes by a diffeomorphism over the
circle. Its differential along the core acts by the prescribed
matrix on normal vectors and by the identity on tangent vectors.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Match

structure Gauge where
  map : Sphere 1 → E 4 →L[ℝ] E 4
  smooth : Smooth map
  invertible : ∀ x, (map x).IsInvertible

namespace Gauge

variable (Q : Gauge)

def inverse : Gauge where
  map x := (Q.map x).inverse
  smooth x := (Q.invertible x).contDiffAt_map_inverse.contMDiffAt.comp x (Q.smooth x)
  invertible x := (Q.invertible x).inverse

def twist (z : Domain 1) : Domain 1 := (z.1,Q.map z.1 z.2)

@[simp] lemma core (x : Sphere 1) : Q.twist (x,0) = (x,0) := by simp [twist]

lemma twist_smooth : ContMDiff (model 1) (model 1) ∞ Q.twist :=
  contMDiff_fst.prodMk ((Q.smooth.comp contMDiff_fst).clm_apply contMDiff_snd)

def diffeo : Diffeomorph (model 1) (model 1) (Domain 1) (Domain 1) ∞ where
  toFun := Q.twist
  invFun := Q.inverse.twist
  left_inv z := Prod.ext rfl ((Q.invertible z.1).inverse_apply_eq.mpr rfl)
  right_inv z := Prod.ext rfl ((Q.invertible z.1).inverse_apply_eq.mp rfl).symm
  contMDiff_toFun := Q.twist_smooth
  contMDiff_invFun := Q.inverse.twist_smooth

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y]

theorem embedding {e : Domain 1 → Y} (he : IsSmoothEmbedding (model 1) (𝓡 5) ∞ e) :
    IsSmoothEmbedding (model 1) (𝓡 5) ∞ (e ∘ Q.twist) := by
  refine ⟨immersion_of_pointwise fun z => ?_,
    he.isEmbedding.comp Q.diffeo.toHomeomorph.isEmbedding⟩
  apply immersion (Eventually.of_forall (he.contMDiff.comp Q.twist_smooth))
  rw [mfderiv_comp z ((he.contMDiff _).mdifferentiableAt (by simp))
    ((Q.twist_smooth z).mdifferentiableAt (by simp))]
  have h := Q.diffeo.isLocalDiffeomorph z
  exact ((he.isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
    (h.mfderivToContinuousLinearEquiv (by simp)).injective

/-- The varying normal change contributes no mixed derivative on
the zero section. -/
lemma derivative (x : Sphere 1) (v : TangentSpace (𝓡 1) x) (w : E 4) :
    mfderiv (model 1) (model 1) Q.twist (x,0)
      (v,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E 4)).symm w) =
    (v,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (Q.map x 0)).symm (Q.map x w)) := by
  let F (z : Domain 1) := Q.map z.1 z.2
  have h : ContMDiff (model 1) (𝓡 4) ∞ F :=
    (Q.smooth.comp contMDiff_fst).clm_apply contMDiff_snd
  have hd := (h (x,0)).mdifferentiableAt (by simp)
  unfold twist
  rw [mfderiv_prodMk mdifferentiableAt_fst hd,mfderiv_fst]
  refine Prod.ext rfl ?_
  change mfderiv (model 1) (𝓡 4) F (x,0)
    (v,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E 4)).symm w) = _
  refine (mfderiv_prod_eq_add_apply hd).trans ?_
  have he : (fun p : Sphere 1 => F (p,0)) = (fun _ => 0) :=
    funext fun p => map_zero (Q.map p)
  dsimp only
  rw [he,mfderiv_const]
  change 0 + mfderiv (𝓡 4) (𝓡 4) (Q.map x) 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E 4)).symm w) = _
  rw [zero_add,mfderiv_eq_fderiv]
  rw [(Q.map x).fderiv]
  rfl

end Gauge

end TwoLink.External.FrameTube
