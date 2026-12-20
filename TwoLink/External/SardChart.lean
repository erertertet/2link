module

public import TwoLink.External.SardFlat
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Scalar coordinates for the dimension induction

A nonzero differential has a scalar projection with nonzero
differential. Such a scalar function can be used as the first
coordinate in a smooth chart on a neighborhood.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {x : E}

lemma nonzero_vector {A : E →L[ℝ] F} (h : A ≠ 0) : ∃ x : E, A x ≠ 0 := by
  by_contra! h'
  exact h (ContinuousLinearMap.ext h')

theorem scalar_component_order {q : WithTop ℕ∞} (hq : q ≠ 0) (hf : ContDiffAt ℝ q f x) (h : fderiv ℝ f x ≠ 0) :
    ∃ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 ∧ fderiv ℝ (ℓ ∘ f) x ≠ 0 := by
  obtain ⟨v,hv⟩ := nonzero_vector h
  obtain ⟨ℓ,_,he⟩ := exists_dual_vector'' ℝ (fderiv ℝ f x v)
  have hl : ℓ (fderiv ℝ f x v) ≠ 0 := he.symm ▸ norm_ne_zero_iff.mpr hv
  refine ⟨ℓ,fun e => hl (by rw [e]; rfl),?_⟩
  rw [(ℓ.hasFDerivAt.comp x (hf.differentiableAt hq).hasFDerivAt).fderiv]
  intro h
  exact hl (DFunLike.congr_fun h v)

theorem scalar_component (hf : ContDiffAt ℝ ∞ f x) (h : fderiv ℝ f x ≠ 0) :
    ∃ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 ∧ fderiv ℝ (ℓ ∘ f) x ≠ 0 :=
  scalar_component_order (by simp) hf h

variable [FiniteDimensional ℝ E]

theorem linear_split {ℓ : E →L[ℝ] ℝ} (h : ℓ ≠ 0) :
    ∃ e : E ≃L[ℝ] ℝ × ℓ.ker, ∀ z, (e z).1 = ℓ z := by
  obtain ⟨y,hy⟩ := nonzero_vector h
  let v := (ℓ y)⁻¹ • y
  have hv : ℓ v = 1 := by simp [v,hy]
  let a (z : E) : ℓ.ker := ⟨z - ℓ z • v,by change ℓ _ = 0; simp [hv]⟩
  let e : E ≃ₗ[ℝ] ℝ × ℓ.ker :=
    { toFun := fun z => (ℓ z,a z)
      invFun := fun p => p.2.val + p.1 • v
      left_inv := fun z => sub_add_cancel _ _
      right_inv := by
        rintro ⟨t,z⟩
        have hz : ℓ z.val = 0 := z.property
        apply Prod.ext
        · simp [hz,hv]
        · apply Subtype.ext
          simp [a,hz,hv]
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add ℓ x y
        · apply Subtype.ext
          simp [a,add_smul]
          abel
      map_smul' := fun t x => by
        apply Prod.ext
        · exact map_smul ℓ t x
        · apply Subtype.ext
          simp [a,smul_sub,smul_smul] }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl⟩

lemma ker_finrank_lt {ℓ : E →L[ℝ] ℝ} (h : ℓ ≠ 0) :
    Module.finrank ℝ ℓ.ker < Module.finrank ℝ E := by
  obtain ⟨e,_⟩ := linear_split h
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_prod,Module.finrank_self]
  omega

theorem inverse_chart_order {q : WithTop ℕ∞} (hq : q ≠ 0) (ho : IsOpen U) (hf : ContDiffOn ℝ q f U)
    (hx : x ∈ U) (h : (fderiv ℝ f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ ContDiffOn ℝ q e.symm e.target := by
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hn : ∀ᶠ y in 𝓝 x, y ∈ U ∧ (fderiv ℝ f y).IsInvertible :=
    (ho.eventually_mem hx).and ((hfx.continuousAt_fderiv hq).eventually h.eventually_nhds)
  obtain ⟨V,hV,hv,hx'⟩ := _root_.mem_nhds_iff.mp hn
  obtain ⟨A,hA⟩ := h
  have hd : HasFDerivAt f A.toContinuousLinearMap x :=
    hA.symm ▸ (hfx.differentiableAt hq).hasFDerivAt
  let e := (hfx.toOpenPartialHomeomorph f hd hq).restrOpen V hv
  refine ⟨e,rfl,⟨hfx.mem_toOpenPartialHomeomorph_source hd hq,hx'⟩,
    fun y hy => (hV hy.2).1,?_⟩
  intro y hy
  obtain ⟨hu,B,hB⟩ := hV (e.map_target hy).2
  have hfy := hf.contDiffAt (ho.mem_nhds hu)
  have hd' : HasFDerivAt f B.toContinuousLinearMap (e.symm y) :=
    hB.symm ▸ (hfy.differentiableAt hq).hasFDerivAt
  exact (e.contDiffAt_symm hy hd' hfy).contDiffWithinAt

theorem scalar_chart_order {q : WithTop ℕ∞} (hq : q ≠ 0) {g : E → ℝ} (ho : IsOpen U) (hg : ContDiffOn ℝ q g U)
    (hx : x ∈ U) (h : fderiv ℝ g x ≠ 0) :
    ∃ e : OpenPartialHomeomorph E (ℝ × (fderiv ℝ g x).ker), (∀ z, (e z).1 = g z) ∧
      x ∈ e.source ∧ e.source ⊆ U ∧ ContDiffOn ℝ q e.symm e.target := by
  obtain ⟨A,hA⟩ := linear_split h
  let π := (ContinuousLinearMap.snd ℝ ℝ (fderiv ℝ g x).ker).comp A.toContinuousLinearMap
  let φ (y : E) := (g y,π y)
  have hφ : ContDiffOn ℝ q φ U := hg.prodMk π.contDiff.contDiffOn
  have hd := ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt
    hq).hasFDerivAt.prodMk π.hasFDerivAt
  have he : (fderiv ℝ φ x).IsInvertible := by
    refine ⟨A,?_⟩
    rw [show fderiv ℝ φ x = _ from hd.fderiv]
    exact ContinuousLinearMap.ext fun y => Prod.ext (hA y) rfl
  obtain ⟨e,he,hs,hu,hd⟩ := inverse_chart_order hq ho hφ hx he
  exact ⟨e,fun z => congrArg Prod.fst (congrFun he z),hs,hu,hd⟩

theorem inverse_chart (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (h : (fderiv ℝ f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  inverse_chart_order (by simp) ho hf hx h

theorem scalar_chart {g : E → ℝ} (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hx : x ∈ U) (h : fderiv ℝ g x ≠ 0) :
    ∃ e : OpenPartialHomeomorph E (ℝ × (fderiv ℝ g x).ker), (∀ z, (e z).1 = g z) ∧
      x ∈ e.source ∧ e.source ⊆ U ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  scalar_chart_order (by simp) ho hg hx h

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
lemma eventually_surjective {A : E →L[ℝ] F} (h : Surjective A) :
    ∀ᶠ B : E →L[ℝ] F in 𝓝 A, Surjective B := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap
    (LinearMap.range_eq_top.mpr h)
  let S := R.toContinuousLinearMap
  have hs : (A.comp S).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ F,ContinuousLinearMap.ext fun y => ?_⟩
    exact (DFunLike.congr_fun hR y).symm
  have hc : Continuous (fun B : E →L[ℝ] F => B.comp S) :=
    continuous_id.clm_comp continuous_const
  filter_upwards [hc.continuousAt.eventually hs.eventually_nhds] with B hB
  intro y
  obtain ⟨z,hz⟩ := hB.surjective y
  exact ⟨S z,hz⟩

omit [FiniteDimensional ℝ E] in
lemma regular_open_order {q : WithTop ℕ∞} (hq : q ≠ 0) (ho : IsOpen U) (hf : ContDiffOn ℝ q f U) :
    IsOpen {x ∈ U | Surjective (fderiv ℝ f x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hs⟩
  have hc := (hf.contDiffAt (ho.mem_nhds hx)).continuousAt_fderiv hq
  exact inter_mem (ho.mem_nhds hx) (hc.eventually (eventually_surjective hs))

omit [FiniteDimensional ℝ E] in
lemma regular_open (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsOpen {x ∈ U | Surjective (fderiv ℝ f x)} :=
  regular_open_order (by simp) ho hf

end TwoLink.External.Sard
