module

public import TwoLink.External.SardSlice

/-!
# Sard's theorem in finite dimensions

For a sufficiently differentiable map on an open subset of a finite-dimensional real normed
space, the critical values have measure zero for every additive Haar
measure on the target. We induct on the source dimension. The stratum
where the entire differential vanishes was treated in SardInduction.
At all other critical points we split off one scalar coordinate and
apply SardSlice on compact subsets of the chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → F} {U : Set E}

lemma critical_change {q : WithTop ℕ∞} (hq : q ≠ 0) (A : F ≃L[ℝ] G) (e : OpenPartialHomeomorph E H)
    (ho : IsOpen U) (hf : ContDiffOn ℝ q f U) (hu : e.source ⊆ U)
    (hs : ContDiffOn ℝ q e.symm e.target) {s : Set E} (he : s ⊆ e.source)
    (hc : s ⊆ critical f U) :
    A '' (f '' s) ⊆ (A ∘ f ∘ e.symm) '' critical (A ∘ f ∘ e.symm) e.target := by
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hx := he hy
  have ht := e.map_source hx
  refine ⟨e y,⟨ht,?_⟩,by simp [e.left_inv hx]⟩
  have hd := ((hs.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt hq).hasFDerivAt
  have h' := ((hf.contDiffAt (ho.mem_nhds (hu (e.map_target ht)))).differentiableAt
    hq).hasFDerivAt
  rw [(A.hasFDerivAt.comp _ (h'.comp _ hd)).fderiv,e.left_inv hx]
  intro h
  apply (hc hy).2
  intro z
  obtain ⟨v,hv⟩ := h (A z)
  exact ⟨fderiv ℝ e.symm (e y) v,A.injective hv⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem nonzero_differential_null (μ : Measure F) [μ.IsAddHaarMeasure]
    (ih : ∀ m < Module.finrank ℝ E, Result m)
    (ho : IsOpen U) (hf : ContDiffOn ℝ (order (Module.finrank ℝ E)) f U) :
    μ (f '' {x ∈ critical f U | fderiv ℝ f x ≠ 0}) = 0 := by
  apply image_null_of_locally_null μ
  rintro x ⟨⟨hx,_⟩,hd⟩
  obtain ⟨ℓ,hℓ,hg⟩ := scalar_component_order (order_ne_zero _) (hf.contDiffAt (ho.mem_nhds hx)) hd
  obtain ⟨A,hA⟩ := linear_split hℓ
  obtain ⟨e,he,hx',hu,hs⟩ :=
    scalar_chart_order (order_ne_zero _) ho (ℓ.contDiff.comp_contDiffOn hf) hx hg
  let g := A ∘ f ∘ e.symm
  have hc : ContDiffOn ℝ (order (Module.finrank ℝ E)) g e.target :=
    A.contDiff.comp_contDiffOn (hf.comp hs (fun _ hy => hu (e.map_target hy)))
  have h₁ (z) (hz : z ∈ e.target) : (g z).1 = z.1 :=
    (hA _).trans ((he _).symm.trans (congrArg Prod.fst (e.right_inv hz)))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hx')
  let K := closedBall x r ∩ {y ∈ U | Surjective (fderiv ℝ f y)}ᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (regular_open_order (order_ne_zero _) ho hf).isClosed_compl
  have hke : K ⊆ e.source := inter_subset_left.trans hb
  have hkc : K ⊆ critical f U := by
    intro y hy
    have hy' := hu (hke hy)
    exact ⟨hy',fun h => hy.2 ⟨hy',h⟩⟩
  refine ⟨K,inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr))
    (mem_of_superset self_mem_nhdsWithin (fun y hy h => hy.1.2 h.2)),?_⟩
  have hi := hk.image_of_continuousOn (hf.continuousOn.mono (hke.trans hu))
  exact sliced_null μ (ih _ (ker_finrank_lt hg)) A e.open_target
    (hc.of_le (order_mono (ker_finrank_lt hg).le)) h₁ hi
    (critical_change (order_ne_zero _) A e ho hf hu hs hke hkc)

theorem result (n : ℕ) : Result n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E F _ _ _ _ _ _ _ _ μ _ f U he ho hf
    subst n
    cases subsingleton_or_nontrivial F with
    | inl hs =>
      have h : critical f U = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        exact fun x hx => hx.2 (fun _ => ⟨0,Subsingleton.elim _ _⟩)
      rw [h,image_empty,measure_empty]
    | inr hn =>
      refine measure_mono_null ?_ (measure_union_null (zero_differential_null μ ih ho hf)
        (nonzero_differential_null μ ih ho hf))
      rintro _ ⟨x,hx,rfl⟩
      by_cases h : fderiv ℝ f x = 0
      · exact Or.inl ⟨x,⟨hx.1,h⟩,rfl⟩
      exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩

theorem critical_values_null_order (μ : Measure F) [μ.IsAddHaarMeasure]
    (ho : IsOpen U) (hf : ContDiffOn ℝ (order (Module.finrank ℝ E)) f U) :
    μ (f '' {x ∈ U | ¬Surjective (fderiv ℝ f x)}) = 0 :=
  result _ μ rfl ho hf

theorem critical_values_null (μ : Measure F) [μ.IsAddHaarMeasure]
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    μ (f '' {x ∈ U | ¬Surjective (fderiv ℝ f x)}) = 0 :=
  critical_values_null_order μ ho (hf.of_le (by simp [order]))

end TwoLink.External.Sard
