module

public import TwoLink.External.FibreLoose
import TwoLink.External.Glue

/-!
# The exterior marking is independent of boundary parametrization

Changing the parametrization of a component fixes its image. We
transport the entire marking along equality of the two complement sets,
including the base point, the projection and the commutative triangle.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Function Set Filter Topology Metric Ambient Manifold MeridianAttach TwoLink.Algebra
open scoped ContDiff Topology Manifold

variable {m : ℕ}

abbrev Param := Sphere 2 ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere 2

def changeParam (L : TwoLink m) (h : Fin m → Param) : TwoLink m where
  component i := L.component i ∘ h i
  smoothEmbedding i := by
    have he := L.smoothEmbedding i
    refine ⟨immersion_of_pointwise fun x => ?_,
      he.isEmbedding.comp (h i).toHomeomorph.isEmbedding⟩
    refine NormalForm.immersion ?_ ?_ (Eventually.of_forall
      (he.contMDiff.comp (h i).contMDiff)) ?_ ?_
    · simp [ModelWithCorners.IsInteriorPoint]
    · simp [ModelWithCorners.IsInteriorPoint]
    · apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_comp x ((he.contMDiff _).mdifferentiableAt (by simp))
        (((h i).contMDiff x).mdifferentiableAt (by simp))]
      exact ((he.isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
        (((h i).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
    intro D hD
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hD]),by simp⟩
  disjoint i j hij := (L.disjoint hij).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)

lemma changeParam_carrier (L : TwoLink m) (h : Fin m → Param) :
    (changeParam L h).carrier = L.carrier :=
  iUnion_congr fun i => (h i).surjective.range_comp _

namespace Meridian.Trace.State

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {L : TwoLink m} {M : Trace L}

theorem transfer {Z : Type} [TopologicalSpace Z] (M : Trace L) {s : Set (Sphere 4)}
    (he : s = L.carrierᶜ) (j : C(↥s,Z)) (k : C(Z,Off M.a))
    (hk : ∀ y, (k (j y)).val = M.f y.val.val) :
    ∃ x : ↥s, ∃ φ : FundamentalGroup Z (j x) →* PrimeQuotient (FundamentalGroup ↥s x),
      φ.comp (FundamentalGroup.map j x) = primeProjection _ := by
  subst s
  obtain ⟨φ,hφ⟩ := M.marked j k hk
  exact ⟨M.x,φ,MonoidHom.ext hφ⟩

variable (S : M.State)

theorem finish_changed {L' : TwoLink m} (he : L'.carrier = L.carrier)
    (F : S.V.Filling (fromSphere L'))
    (h : ∀ i, S.V.region ∩ S.fibre i ⊆ F.disk i '' closedBall 0 1) :
    Nonempty (InitialFilling L') := by
  have hc : ∀ p : F.Outside, S.f p.val.val ∉ range (center M.a) := by
    rintro p ⟨i,hi⟩
    obtain ⟨u,hu,hu'⟩ := h i ⟨p.val.property,hi.symm⟩
    exact p.property i u hu hu'
  let k : C(F.Outside,Off M.a) :=
    ⟨_,(S.f.continuous.comp continuous_subtypeVal.subtypeVal).subtype_mk hc⟩
  obtain ⟨x,φ,hφ⟩ := transfer M (congrArg compl he) F.bottom k (fun y => S.incoming y.val)
  exact ⟨⟨x,S.V,F,S.k,S.frame,φ,hφ⟩⟩

end Meridian.Trace.State
end TwoLink.External
