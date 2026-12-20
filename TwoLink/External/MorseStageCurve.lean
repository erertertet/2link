module

public import TwoLink.External.MorseStage
public import TwoLink.External.CurvePush

/-!
# Attaching circles and belt circles as two-sided curves
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold SurgerySpace Topology

def cylinderLine : ℝ ≃L[ℝ] E 1 :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin,Module.finrank_self])

def cylinder : (Sphere 1 × ℝ) ≃ₘ^∞⟮Curve.Tube.model, Model 1 0⟯ Patch 1 0 where
  toFun q := (q.1,cylinderLine q.2)
  invFun z := (z.1,cylinderLine.symm z.2)
  left_inv _ := Prod.ext rfl (cylinderLine.symm_apply_apply _)
  right_inv _ := Prod.ext rfl (cylinderLine.apply_symm_apply _)
  contMDiff_toFun := contMDiff_fst.prodMk (cylinderLine.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (cylinderLine.symm.contDiff.contMDiff.comp contMDiff_snd)

def curve {Y : Type} [TopologicalSpace Y] (T : Tube Y 1 0) : Curve.Tube Y :=
  ⟨T.map ∘ cylinder,T.emb.comp cylinder.toHomeomorph.isOpenEmbedding⟩

lemma curve_core {Y : Type} [TopologicalSpace Y] (T : Tube Y 1 0) (u : Sphere 1) :
    (curve T).map (u,0) = T.map (u,0) := by
  change T.map (u,cylinderLine 0) = _
  rw [map_zero]

lemma curve_smooth {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 2) Y]
    {T : Tube Y 1 0} (h : IsLocalDiffeomorph (Model 1 0) (𝓡 2) ∞ T.map) :
    (curve T).Smooth := fun z => (cylinder.isLocalDiffeomorph z).comp _ _ (h _)

namespace Stage

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X]
  {f : X → ℝ}

def beltCurve (S : Stage f 1 2) : Curve.Tube S.B.Space := curve S.belt
def attachCurve (S : Stage f 2 1) : Curve.Tube S.A.Space := curve S.attach

lemma beltCurve_smooth (S : Stage f 1 2) : S.beltCurve.Smooth :=
  curve_smooth S.crossing.upper.local_diffeo

lemma attachCurve_smooth (S : Stage f 2 1) : S.attachCurve.Smooth :=
  curve_smooth S.crossing.lower.local_diffeo

end Stage
end TwoLink.External.Morse
