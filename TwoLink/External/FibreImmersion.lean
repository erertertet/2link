module

public import TwoLink.External.FibreMatch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth immersion through a surgery chart

A map is smooth with injective derivative near a point in the
sense needed for surgery if this holds after precomposition with
a local diffeomorphism there.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Filter Function Manifold
open scoped Manifold Topology ContDiff

variable {A B D H G K X Y Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace G Y] [ChartedSpace K Z]

structure ImmersionGerm (I : ModelWithCorners ℝ A H) (J : ModelWithCorners ℝ B G)
    (f : X → Y) (x : X) : Prop where
  smooth : ∀ᶠ y in 𝓝 x, ContMDiffAt I J ∞ f y
  inj : Injective (mfderiv I J f x)

namespace ImmersionGerm

variable {I : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ B G}
    {L : ModelWithCorners ℝ D K} {x : X} {f : X → Y} {g : Y → Z}

theorem chart (h : IsLocalDiffeomorphAt I J ∞ f x) : ImmersionGerm I J f x := by
  refine ⟨?_,(h.mfderivToContinuousLinearEquiv (by simp)).injective⟩
  obtain ⟨e,hx,he⟩ := h
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (show IsLocalDiffeomorphAt I J ∞ f y from ⟨e,hy,he⟩).contMDiffAt

theorem compose (hg : ImmersionGerm J L g (f x)) (hf : ImmersionGerm I J f x) :
    ImmersionGerm I L (g ∘ f) x := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hf.smooth.self_of_nhds.continuousAt.eventually hg.smooth]
      with y h h'
    exact h'.comp y h
  rw [mfderiv_comp x (hg.smooth.self_of_nhds.mdifferentiableAt (by simp))
    (hf.smooth.self_of_nhds.mdifferentiableAt (by simp))]
  exact hg.inj.comp hf.inj

theorem congr {k : X → Y} (h : ImmersionGerm I J f x) (he : k =ᶠ[𝓝 x] f) :
    ImmersionGerm I J k x := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.smooth,eventually_eventually_nhds.mpr he] with y hy hy'
    exact hy.congr_of_eventuallyEq hy'
  rw [he.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp h.inj

theorem of_chart (h : IsLocalDiffeomorphAt I J ∞ f x) (he : ImmersionGerm I L (g ∘ f) x) :
    ImmersionGerm J L g (f x) := by
  have hc : ImmersionGerm I L (g ∘ f) (h.localInverse (f x)) := by
    rwa [h.localInverse_left_inv h.localInverse_mem_target]
  apply (hc.compose (chart h.localInverse_isLocalDiffeomorphAt)).congr
  exact h.localInverse_eventuallyEq_right.mono fun _ e => congrArg g e.symm

end ImmersionGerm
end TwoLink.External
