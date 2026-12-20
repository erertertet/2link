module

public import TwoLink.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth embeddings of equal-dimensional manifolds

The normal form of an immersion is open if the dimensions coincide.
A continuous inverse on the image is smooth by the immersion test.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.OpenImmersion

open Function Set Topology Filter Manifold
open scoped Manifold ContDiff

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [ChartedSpace A X] [ChartedSpace B Y] {f : X → Y}

theorem isOpen [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (hf : IsSmoothEmbedding 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (he : Module.finrank ℝ A = Module.finrank ℝ B) :
    IsOpenEmbedding f := by
  refine ⟨hf.isEmbedding,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  let h := hf.isImmersion.isImmersionAt x
  let L : A →L[ℝ] B :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hi : Injective L := fun _ _ e => congrArg Prod.fst (h.equiv.injective e)
  have hs : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) he).mp hi
  have key (z) (hz : z ∈ h.domChart.source) :
      h.codChart (f z) = L (h.domChart z) := by
    have hz' : z ∈ (h.domChart.extend 𝓘(ℝ,A)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend 𝓘(ℝ,A)).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend 𝓘(ℝ,A)).left_inv hz'] at hh
    exact hh
  have ho := L.isOpenMap hs _ h.domChart.open_target
  have hm : h.codChart (f x) ∈ L '' h.domChart.target :=
    ⟨h.domChart x,h.domChart.map_source h.mem_domChart_source,(key x h.mem_domChart_source).symm⟩
  have hn := (h.codChart.continuousAt h.mem_codChart_source).preimage_mem_nhds
    (ho.mem_nhds hm)
  filter_upwards [hn,h.codChart.open_source.mem_nhds h.mem_codChart_source] with y hy hy'
  obtain ⟨u,hu,hh⟩ := hy
  have hd := h.domChart.map_target hu
  refine ⟨h.domChart.symm u,h.codChart.injOn (h.source_subset_preimage_source hd) hy' ?_⟩
  rw [key _ hd,h.domChart.right_inv hu,hh]

variable [Nonempty X]

theorem inverse (hf : IsSmoothEmbedding 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (ho : IsOpenEmbedding f) {y : Y} (hy : y ∈ range f) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ (ho.toOpenPartialHomeomorph f).symm y := by
  have ht : y ∈ (ho.toOpenPartialHomeomorph f).target := by
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  apply (ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt _)).mpr
  refine ⟨(ho.toOpenPartialHomeomorph f).symm.continuousAt ht,?_⟩
  apply (contMDiffAt_id (I := 𝓘(ℝ,B)) (n := ∞) (x := y)).congr_of_eventuallyEq
  filter_upwards [ho.isOpen_range.mem_nhds hy] with z hz
  exact ho.toOpenPartialHomeomorph_right_inv _ hz

theorem localDiffeomorph (hf : IsSmoothEmbedding 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (ho : IsOpenEmbedding f) : IsLocalDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f := by
  let e := ho.toOpenPartialHomeomorph f
  have inv : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ e.symm e.target := by
    rw [show e.target = range f from ho.toOpenPartialHomeomorph_target _]
    exact fun _ hy => (inverse hf ho hy).contMDiffWithinAt
  let a : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) X Y ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,hf.contMDiff.contMDiffOn,inv⟩
  exact fun x => PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ a (mem_univ x)

end TwoLink.External.OpenImmersion
