module

public import TwoLink.External.SpinRotation
public import TwoLink.External.FibreSurgery
import TwoLink.External.NormalForm
import TwoLink.External.Glue

/-!
# A single normal turn of a solid torus

The turn is a diffeomorphism of the parametrizing solid torus over its
circle. In particular the core and the whole image are unchanged.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open SurgerySpace Function Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace Spin

def turn (z : Patch 1 1) : Patch 1 1 := (z.1,rotation z.1 z.2)

def undo (z : Patch 1 1) : Patch 1 1 := (z.1,(rotation z.1).inverse z.2)

def turnDiffeo : Diffeomorph (Model 1 1) (Model 1 1) (Patch 1 1) (Patch 1 1) ∞ where
  toFun := turn
  invFun := undo
  left_inv z := Prod.ext rfl ((rotation_invertible z.1).inverse_apply_eq.mpr rfl)
  right_inv z := Prod.ext rfl ((rotation_invertible z.1).inverse_apply_eq.mp rfl).symm
  contMDiff_toFun := contMDiff_fst.prodMk
    ((rotation_smooth.comp contMDiff_fst).clm_apply contMDiff_snd)
  contMDiff_invFun := by
    have hs : FrameTube.Smooth (fun x => (rotation x).inverse) :=
      fun x => (rotation_invertible x).contDiffAt_map_inverse.contMDiffAt.comp x (rotation_smooth x)
    exact contMDiff_fst.prodMk ((hs.comp contMDiff_fst).clm_apply contMDiff_snd)

lemma turn_embedding {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
    [IsManifold (𝓡 3) ∞ X] {f : Patch 1 1 → X}
    (hf : IsSmoothEmbedding (Model 1 1) (𝓡 3) ∞ f) :
    IsSmoothEmbedding (Model 1 1) (𝓡 3) ∞ (f ∘ turn) := by
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : ContMDiff (Model 1 1) (Model 1 1) ∞ turn := turnDiffeo.contMDiff_toFun
  refine ⟨immersion_of_pointwise fun z => ?_,
    hf.isEmbedding.comp turnDiffeo.toHomeomorph.isEmbedding⟩
  have hi : Injective (mfderiv (Model 1 1) (𝓡 3) (f ∘ turn) z) := by
    rw [mfderiv_comp z ((hf.contMDiff _).mdifferentiableAt (by simp))
      ((ht z).mdifferentiableAt (by simp))]
    exact ((hf.isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
      ((turnDiffeo.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).injective
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall (hf.contMDiff.comp ht))
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hi) ?_
  · simp [ModelWithCorners.IsInteriorPoint,Model]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩

end Spin

namespace FibreBody.Site

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold

variable {B : FibreBody} (P : B.Site)

def twisted : B.Site where
  t := neighborhood (p := 1) (q := 1) (n := 3) rfl (Spin.turn_embedding P.smooth)
  smooth := Spin.turn_embedding P.smooth
  inside := by
    apply Subset.trans (closure_mono _) P.inside
    rintro _ ⟨z,rfl⟩
    exact mem_range_self (Spin.turn z)

lemma twisted_map (x : Sphere 1) (v : E 2) :
    P.twisted.t.map (x,v) = P.t.map (x,Spin.rotation x v) := rfl

lemma twisted_core (x : Sphere 1) : P.twisted.t.core x = P.t.core x := by
  rw [Tube.core,twisted_map,map_zero]
  rfl

lemma twisted_range : range P.twisted.t.map = range P.t.map := by
  change range (P.t.map ∘ Spin.turnDiffeo) = _
  rw [range_comp,show range (Spin.turnDiffeo : Patch 1 1 → Patch 1 1) = univ from
    Spin.turnDiffeo.surjective.range_eq,image_univ]

end FibreBody.Site
end TwoLink.External
