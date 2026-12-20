module

public import TwoLink.External.SardRegular

/-!
# Sard's theorem under pointwise hypotheses

Infinite-order differentiability at a point does not impose a single
smooth neighborhood. Only a fixed finite order depending on the source
dimension is needed, so the local hypotheses suffice on arbitrary sets.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {G : Set E}

theorem critical_values_null_at [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (hf : ∀ x ∈ G, ContDiffAt ℝ ∞ f x) :
    μ (f '' {x ∈ G | ¬Surjective (fderiv ℝ f x)}) = 0 := by
  apply image_null_of_locally_null μ
  intro x hx
  obtain ⟨V,hv,hc⟩ := (hf x hx.1).contDiffOn
    (m := order (Module.finrank ℝ E)) (by simp [order]) (by
      have h (k : ℕ) : (k : WithTop ℕ∞) ≠ ∞ := by simp
      exact fun he => (h _ he).elim)
  refine ⟨_ ∩ interior V,inter_mem_nhdsWithin _ (interior_mem_nhds.mpr hv),?_⟩
  refine measure_mono_null ?_
    (critical_values_null_order μ isOpen_interior (hc.mono interior_subset))
  exact image_mono (fun _ hy => ⟨hy.2,hy.1.2⟩)

theorem ae_regular_at [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (hf : ∀ x ∈ G, ContDiffAt ℝ ∞ f x) :
    ∀ᵐ y ∂μ, Regular f G y := by
  rw [ae_iff]
  refine measure_mono_null ?_ (critical_values_null_at μ hf)
  intro y hy
  change ¬ Regular f G y at hy
  unfold Regular at hy
  push Not at hy
  obtain ⟨x,hx,he,hs⟩ := hy
  exact ⟨x,⟨hx,hs⟩,he⟩

theorem dense_regular_at (hf : ∀ x ∈ G, ContDiffAt ℝ ∞ f x) :
    Dense {y | Regular f G y} := by
  let _ := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact dense_of_ae (ae_regular_at Measure.addHaar hf)

end TwoLink.External.Sard
