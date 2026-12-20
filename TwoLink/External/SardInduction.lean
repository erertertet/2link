module

public import TwoLink.External.SardChart

/-!
# Dimension reduction for the zero differential

At points where all derivatives through order k vanish and one of
order k+1 does not, a scalar projection of the kth derivative cuts
out a local hypersurface. Restricting the map to that hypersurface
preserves the zero differential.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U s : Set E}

def critical (f : E → F) (U : Set E) : Set E :=
  {x ∈ U | ¬Surjective (fderiv ℝ f x)}

/-- A sufficient order of differentiability for this induction. -/
def order (n : ℕ) : WithTop ℕ∞ := ((n + 1)^2 : ℕ)

lemma order_ne_zero (n : ℕ) : order n ≠ 0 := by
  unfold order
  positivity

lemma order_mono {m n : ℕ} (h : m ≤ n) : order m ≤ order n := by
  unfold order
  gcongr

lemma order_high (n : ℕ) : (↑(n+1 : ℕ) : WithTop ℕ∞) ≤ order n := by
  unfold order
  exact_mod_cast (show n+1 ≤ (n+1)^2 by nlinarith)

lemma order_step {k n : ℕ} (h : k ≤ n) : order (n-1) + k ≤ order n := by
  unfold order
  cases n with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ n =>
    simp only [Nat.add_sub_cancel]
    exact_mod_cast (show (n+1)^2 + k ≤ (n+1+1)^2 by nlinarith)

def Result (n : ℕ) : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
    {f : E → F} {U : Set E}, Module.finrank ℝ E = n → IsOpen U → ContDiffOn ℝ (order n) f U →
      μ (f '' critical f U) = 0

/-- In a scalar chart this is the open domain of the slice at t. -/
def slice (V : Set (ℝ × E)) (t : ℝ) : Set E := Prod.mk t ⁻¹' V

omit [NormedSpace ℝ E] in
lemma slice_open {V : Set (ℝ × E)} (hv : IsOpen V) (t : ℝ) : IsOpen (slice V t) :=
  hv.preimage (continuous_const.prodMk continuous_id)

lemma slice_smooth {q : WithTop ℕ∞} {V : Set (ℝ × E)} {g : ℝ × E → F} (hg : ContDiffOn ℝ q g V) (t : ℝ) :
    ContDiffOn ℝ q (g ∘ Prod.mk t) (slice V t) :=
  hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _)

variable [FiniteDimensional ℝ E] [MeasurableSpace F] (μ : Measure F)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma image_null_of_locally_null
    (h : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, μ (f '' V) = 0) : μ (f '' s) = 0 := by
  choose! V hv hn using h
  obtain ⟨T,ht,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hv
  apply measure_mono_null (image_mono (f := f) hs)
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff hc).mpr fun x hx => hn x (ht hx)

variable [FiniteDimensional ℝ F] [BorelSpace F] [μ.IsAddHaarMeasure] [Nontrivial F]

lemma zero_on_slice (ih : ∀ m < Module.finrank ℝ E, Result m)
    (ho : IsOpen U) (hf : ContDiffOn ℝ (order (Module.finrank ℝ E)) f U) (hs : s ⊆ U)
    (hz : ∀ y ∈ s, fderiv ℝ f y = 0) {g : E → ℝ} (hg : ContDiffOn ℝ (order (Module.finrank ℝ E - 1)) g U)
    (hv : ∀ y ∈ s, g y = 0) {x : E} (hx : x ∈ s) (hd : fderiv ℝ g x ≠ 0) :
    ∃ V ∈ 𝓝[s] x, μ (f '' V) = 0 := by
  obtain ⟨e,he,hx',hu,hc⟩ := scalar_chart_order (order_ne_zero _) ho hg (hs hx) hd
  refine ⟨s ∩ e.source,inter_mem_nhdsWithin s (e.open_source.mem_nhds hx'),?_⟩
  let p := e.symm ∘ Prod.mk (0 : ℝ)
  have hm : MapsTo p (slice e.target 0) U := fun _ hy => hu (e.map_target hy)
  have hp := slice_smooth hc 0
  have ht := slice_open e.open_target 0
  have h₁ := order_mono (Nat.sub_le (Module.finrank ℝ E) 1)
  have h₂ := order_mono (Nat.le_sub_one_of_lt (ker_finrank_lt hd))
  have H := ih _ (ker_finrank_lt hd) μ rfl ht (((hf.of_le h₁).comp hp hm).of_le h₂)
  refine measure_mono_null ?_ H
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  have he' : (0,(e y).2) = e y := Prod.ext ((he y).trans (hv y hy)).symm rfl
  have hs' : (e y).2 ∈ slice e.target 0 := by
    change (0,(e y).2) ∈ e.target
    rw [he']
    exact e.map_source hy'
  have hpy : p (e y).2 = y := by
    change e.symm (0,(e y).2) = y
    rw [he',e.left_inv hy']
  refine ⟨(e y).2,⟨hs',?_⟩,congrArg f hpy⟩
  rw [fderiv_comp _
    ((hf.contDiffAt (ho.mem_nhds (hm hs'))).differentiableAt (order_ne_zero _))
    ((hp.contDiffAt (ht.mem_nhds hs')).differentiableAt (order_ne_zero _)),hpy,hz y hy,
    ContinuousLinearMap.zero_comp]
  intro h
  obtain ⟨z,hz⟩ := exists_ne (0 : F)
  obtain ⟨w,hw⟩ := h z
  exact hz hw.symm

lemma layer_null (ih : ∀ m < Module.finrank ℝ E, Result m)
    (ho : IsOpen U) (hf : ContDiffOn ℝ (order (Module.finrank ℝ E)) f U) (hs : s ⊆ U)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ Module.finrank ℝ E) (h : ∀ y ∈ s, Flat f k y)
    (hn : ∀ y ∈ s, iteratedFDeriv ℝ (k+1) f y ≠ 0) :
    μ (f '' s) = 0 := by
  have hc : ContDiffOn ℝ (order (Module.finrank ℝ E - 1)) (iteratedFDeriv ℝ k f) U := fun y hy =>
    ((hf.contDiffAt (ho.mem_nhds hy)).iteratedFDeriv_right (order_step hk')).contDiffWithinAt
  apply image_null_of_locally_null μ
  intro x hx
  have hd : fderiv ℝ (iteratedFDeriv ℝ k f) x ≠ 0 := by
    intro he
    apply hn x hx
    rw [← norm_eq_zero,← norm_fderiv_iteratedFDeriv,he]
    exact @norm_zero (E →L[ℝ] (E [×k]→L[ℝ] F)) _
  obtain ⟨ℓ,_,hl⟩ := scalar_component_order (order_ne_zero _) (hc.contDiffAt (ho.mem_nhds (hs hx))) hd
  refine zero_on_slice μ ih ho hf hs (fun y hy => (h y hy).first hk)
    (ℓ.contDiff.comp_contDiffOn hc) ?_ hx hl
  intro y hy
  rw [comp_apply,h y hy k hk le_rfl,map_zero]

theorem zero_differential_null (ih : ∀ m < Module.finrank ℝ E, Result m)
    (ho : IsOpen U) (hf : ContDiffOn ℝ (order (Module.finrank ℝ E)) f U) :
    μ (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  let s (k : ℕ) := {x ∈ U | fderiv ℝ f x = 0 ∧ ¬Flat f (k+1) x}
  have hn (k : ℕ) (hkn : k ≤ Module.finrank ℝ E) : μ (f '' s k) = 0 := by
    induction k with
    | zero =>
      have h : s 0 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨_,hx,h⟩
        apply h
        intro j hj hk
        obtain rfl : j = 1 := by omega
        rw [← norm_eq_zero,norm_iteratedFDeriv_one,hx,norm_zero]
      rw [h,image_empty,measure_empty]
    | succ k ih' =>
      let t := {x ∈ U | Flat f (k+1) x ∧ iteratedFDeriv ℝ (k+1+1) f x ≠ 0}
      have ht : μ (f '' t) = 0 :=
        layer_null μ ih ho hf (fun _ hx => hx.1) (Nat.succ_pos k) hkn
          (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
      refine measure_mono_null ?_ (measure_union_null (ih' (by omega)) ht)
      rintro _ ⟨x,⟨hx,hz,h⟩,rfl⟩
      by_cases hp : Flat f (k+1) x
      · refine Or.inr ⟨x,⟨hx,hp,?_⟩,rfl⟩
        intro he
        apply h
        intro j hj hk
        rcases hk.eq_or_lt with h' | h'
        · exact h'.symm ▸ he
        exact hp j hj (by omega)
      exact Or.inl ⟨x,⟨hx,hz,hp⟩,rfl⟩
  let n := Module.finrank ℝ E
  have ht : μ (f '' {x ∈ U | Flat f n x}) = 0 :=
    flat_null_order μ ho (hf.of_le (order_high _)) (fun _ hx => hx.1) (fun _ hx => hx.2)
  refine measure_mono_null ?_ (measure_union_null (hn n le_rfl) ht)
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  by_cases hp : Flat f (n+1) x
  · exact Or.inr ⟨x,⟨hx,fun j hj hk => hp j hj (by omega)⟩,rfl⟩
  exact Or.inl ⟨x,⟨hx,hz,hp⟩,rfl⟩

end TwoLink.External.Sard
