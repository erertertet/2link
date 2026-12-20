module

public import TwoLink.External.SardInduction

/-!
# Slicing the critical values where one coordinate is regular

If a map in product coordinates fixes the first coordinate, its
differential is surjective whenever that of the corresponding slice
is. The dimension induction on every slice and Fubini's theorem
then give measure zero for compact sets of critical values.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def sectionMap (g : ℝ × E → ℝ × G) (t : ℝ) (y : E) := (g (t,y)).2

lemma surjective_of_section {g : ℝ × E → ℝ × G} {t : ℝ} {y : E}
    (hg : DifferentiableAt ℝ g (t,y)) (he : ∀ᶠ z in 𝓝 (t,y), (g z).1 = z.1)
    (h : Surjective (fderiv ℝ (sectionMap g t) y)) :
    Surjective (fderiv ℝ g (t,y)) := by
  let D := fderiv ℝ g (t,y)
  have hd : HasFDerivAt g D (t,y) := hg.hasFDerivAt
  have h₁ (z : ℝ × E) : (D z).1 = z.1 := by
    have hfst := hd.fst.unique (hasFDerivAt_fst.congr_of_eventuallyEq he)
    exact DFunLike.congr_fun hfst z
  have h₂ (v : E) : fderiv ℝ (sectionMap g t) y v = (D (0,v)).2 := by
    have h' := (hd.snd.comp y (hasFDerivAt_prodMk_right t y)).fderiv
    exact DFunLike.congr_fun h' v
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := h (b - (D (a,0)).2)
  refine ⟨(a,0) + (0,v),Prod.ext (by rw [h₁]; simp) ?_⟩
  change (D _).2 = b
  rw [map_add,Prod.snd_add,← h₂,hv,add_sub_cancel]

variable {V : Set (ℝ × E)} {g : ℝ × E → ℝ × G}

lemma critical_slice (ho : IsOpen V) (hg : ContDiffOn ℝ (order (Module.finrank ℝ E)) g V)
    (he : ∀ z ∈ V, (g z).1 = z.1) (t : ℝ) :
    slice (g '' critical g V) t ⊆ sectionMap g t '' critical (sectionMap g t) (slice V t) := by
  intro b hb
  obtain ⟨⟨a,y⟩,⟨hv,hc⟩,hy⟩ := hb
  obtain rfl : a = t := (he (a,y) hv).symm.trans (congrArg Prod.fst hy)
  refine ⟨y,⟨hv,?_⟩,congrArg Prod.snd hy⟩
  exact fun h => hc (surjective_of_section
    ((hg.contDiffAt (ho.mem_nhds hv)).differentiableAt (order_ne_zero _))
    (by filter_upwards [ho.mem_nhds hv] with z hz using he z hz) h)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure F) [μ.IsAddHaarMeasure]

theorem null_of_slices (A : F ≃L[ℝ] ℝ × G) {s : Set F} (hs : IsCompact s)
    (h : ∀ t : ℝ, Measure.addHaar (slice (A '' s) t) = 0) : μ s = 0 := by
  have hm := (hs.image A.continuous).measurableSet
  have hn : ((Measure.addHaar : Measure ℝ).prod Measure.addHaar) (A '' s) = 0 := by
    rw [Measure.prod_apply hm]
    unfold slice at h
    simp only [h,lintegral_zero]
  have := A.isAddHaarMeasure_map μ
  have hk := Measure.absolutelyContinuous_isAddHaarMeasure (μ.map A) _ hn
  rwa [Measure.map_apply A.continuous.measurable hm,preimage_image_eq _ A.injective] at hk

theorem sliced_null (ih : Result (Module.finrank ℝ E)) (A : F ≃L[ℝ] ℝ × G)
    (ho : IsOpen V) (hg : ContDiffOn ℝ (order (Module.finrank ℝ E)) g V) (he : ∀ z ∈ V, (g z).1 = z.1)
    {s : Set F} (hs : IsCompact s) (h : A '' s ⊆ g '' critical g V) : μ s = 0 := by
  apply null_of_slices μ A hs
  intro t
  have hc : ContDiffOn ℝ (order (Module.finrank ℝ E)) (sectionMap g t) (slice V t) := (slice_smooth hg t).snd
  refine measure_mono_null ?_ (ih Measure.addHaar rfl (slice_open ho t) hc)
  exact (preimage_mono h).trans (critical_slice ho hg he t)

end TwoLink.External.Sard
