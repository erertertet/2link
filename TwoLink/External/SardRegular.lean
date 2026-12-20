module

public import TwoLink.External.Sard

/-!
# Regular values and discrete fibers

Regular values form a dense set. In equal dimensions the inverse
function theorem makes their fibers discrete, hence finite after
intersection with a compact subset of the domain.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

theorem dense_of_ae {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    Dense {x | P x} := by
  rw [dense_iff_inter_open]
  intro U hu hn
  by_contra hc
  have hs : U ⊆ {x | ¬P x} := fun x hx hp => hc ⟨x,hx,hp⟩
  exact (hu.measure_pos μ hn).ne' (measure_mono_null hs (ae_iff.mp h))

theorem compact_level {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : X → Y} {K : Set X} (hk : IsCompact K) (hf : ContinuousOn f K) (y : Y) :
    IsCompact {x ∈ K | f x = y} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hc : IsClosed {x : K | f x.val = y} :=
    (isClosed_singleton (x := y)).preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  convert hc.isCompact.image continuous_subtypeVal using 1
  ext x
  exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {U : Set E} {y : F}

def Regular (f : E → F) (U : Set E) (y : F) : Prop :=
  ∀ x ∈ U, f x = y → Surjective (fderiv ℝ f x)

theorem ae_regular [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ᵐ y ∂μ, Regular f U y := by
  rw [ae_iff]
  refine measure_mono_null ?_ (critical_values_null μ ho hf)
  intro y hy
  change ¬ Regular f U y at hy
  unfold Regular at hy
  push Not at hy
  obtain ⟨x,hx,he,hs⟩ := hy
  exact ⟨x,⟨hx,hs⟩,he⟩

theorem dense_regular (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    Dense {y | Regular f U y} := by
  let _ := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact dense_of_ae (ae_regular Measure.addHaar ho hf)

theorem invertible_of_surjective {A : E →L[ℝ] F}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (h : Surjective A) : A.IsInvertible := by
  have hi : Injective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hd).mpr h
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,h⟩).toContinuousLinearEquiv,rfl⟩

theorem Regular.discrete (h : Regular f U y) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsDiscrete {x ∈ U | f x = y} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hx,rfl⟩
  obtain ⟨e,he,hs,_⟩ := inverse_chart ho hf hx (invertible_of_surjective hd (h x hx rfl))
  refine ⟨e.source,e.open_source,?_⟩
  ext z
  constructor
  · intro hz
    exact e.injOn hz.1 hs (by rw [he]; exact hz.2.2)
  · rintro rfl
    exact ⟨hs,hx,rfl⟩

theorem Regular.finite (h : Regular f U y) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {K : Set E} (hk : IsCompact K) (hu : K ⊆ U) :
    {x ∈ K | f x = y}.Finite :=
  (compact_level hk (hf.continuousOn.mono hu) y).finite <|
    (h.discrete hd ho hf).mono (fun _ hz => ⟨hu hz.1,hz.2⟩)

end TwoLink.External.Sard
