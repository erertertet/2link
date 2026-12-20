module

public import TwoLink.External.DiskLocal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Equatorial coordinates, reflections and codimension-one germs

Use a product with an ordinary real coordinate for derivatives and
the Euclidean direct sum for norm estimates. Reflection fixes the
equator pointwise, so its use to correct orientation does not change
any prescribed parametrizations in the equator.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open scoped ContDiff Topology
open Function Set Filter Metric

def stackIso (n : ℕ) : WithLp 2 (E n × ℝ) ≃ₗᵢ[ℝ] E (n+1) :=
  ((stdOrthonormalBasis ℝ _).reindex (finCongr (by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (E n) ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]))).repr

/-- Isometric stacking with a real coordinate, using the ordinary product
as the source for calculus. -/
def stack (n : ℕ) : (E n × ℝ) ≃L[ℝ] E (n+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) ℝ).symm.trans
    (stackIso n).toContinuousLinearEquiv

variable {n : ℕ}

@[simp] lemma stack_zero (n : ℕ) : stack n (0,0) = 0 := map_zero _

lemma stack_norm_sq (z : E n) (t : ℝ) : ‖stack n (z,t)‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
  change ‖stackIso n (WithLp.toLp 2 (z,t))‖ ^ 2 = _
  rw [(stackIso n).norm_map,WithLp.prod_norm_sq_eq_of_L2]
  change ‖z‖ ^ 2 + ‖t‖ ^ 2 = _
  rw [Real.norm_eq_abs,sq_abs]

def equator (n : ℕ) : E n →L[ℝ] E (n+1) :=
  (stack n).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def reverse (n : ℕ) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) :=
  (equator n).toLinearMap.range.reflection

lemma reverse_stack (z : E n) : reverse n (stack n (z,0)) = stack n (z,0) :=
  Submodule.reflection_mem_subspace_eq_self (K := (equator n).toLinearMap.range) ⟨z,rfl⟩

lemma reverse_det (n : ℕ) :
    LinearMap.det (reverse n).toLinearMap = -1 := by
  have hi : Injective (equator n).toLinearMap := fun _ _ h =>
    congrArg Prod.fst ((stack n).injective h)
  have hr := (equator n).toLinearMap.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj hi,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at hr
  rw [reverse,Submodule.det_reflection,show Module.finrank ℝ _ = 1 by omega,pow_one]

lemma det_reverse {f : E (n+1) → E (n+1)} (hf : ContDiffAt ℝ ∞ f 0) :
    LinearMap.det (fderiv ℝ (f ∘ reverse n) 0).toLinearMap =
      -LinearMap.det (fderiv ℝ f 0).toLinearMap := by
  have he : DifferentiableAt ℝ f (reverse n 0) := by
    rw [map_zero]
    exact hf.differentiableAt (by simp)
  rw [fderiv_comp 0 he ((reverse n).toContinuousLinearEquiv.differentiable _),
    map_zero,show fderiv ℝ (reverse n) 0 = (reverse n).toContinuousLinearEquiv.toContinuousLinearMap from (reverse n).toContinuousLinearEquiv.fderiv]
  change LinearMap.det (_ ∘ₗ (reverse n).toLinearMap) = _
  rw [LinearMap.det_comp,reverse_det,mul_neg_one]


/-- Extend a regular hypersurface germ to a full-dimensional germ.
The last coordinate points along any linear complement of the tangent
space at the base point. -/
lemma ambient_germ {g : E n → E (n+1)} {U : Set (E n)}
    (hu : U ∈ 𝓝 0) (hg : ContDiffOn ℝ ∞ g U)
    (hi : Injective (fderiv ℝ g 0)) :
    ∃ (V : Set (E (n+1))) (F : E (n+1) → E (n+1)), V ∈ 𝓝 0 ∧ ContDiffOn ℝ ∞ F V ∧
      Injective (fderiv ℝ F 0) ∧ ∀ z, F (stack n (z,0)) = g z := by
  let A := fderiv ℝ g 0
  have hn : ¬Surjective A := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) h
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at he
    omega
  unfold Surjective at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  let B := (ContinuousLinearMap.fst ℝ (E n) ℝ).comp
    (stack n).symm.toContinuousLinearMap
  let C := (ContinuousLinearMap.snd ℝ (E n) ℝ).comp
    (stack n).symm.toContinuousLinearMap
  let F (x) := g (B x) + C x • v
  have hm : B ⁻¹' U ∈ 𝓝 (0 : E (n+1)) :=
    B.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hu)
  refine ⟨B ⁻¹' U,F,hm,(hg.comp B.contDiff.contDiffOn (mapsTo_preimage _ _)).add
    (C.contDiff.contDiffOn.smul contDiffOn_const),?_,?_⟩
  · have h₁ : HasFDerivAt g A (B 0) := by
      rw [map_zero]
      exact ((hg.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt F (A.comp B + C.smulRight v) 0 :=
      (h₁.comp 0 B.hasFDerivAt).add (C.smulRight v).hasFDerivAt
    rw [hd.fderiv,injective_iff_map_eq_zero]
    intro x h
    change A (B x) + C x • v = 0 at h
    have hC : C x = 0 := by
      by_contra hc
      apply hv ((-(C x)⁻¹) • B x)
      rw [map_smul,eq_neg_of_add_eq_zero_left h,neg_smul,smul_neg,
        inv_smul_smul₀ hc,neg_neg]
    rw [hC,zero_smul,add_zero] at h
    have hB := hi (h.trans (map_zero A).symm)
    apply (stack n).symm.injective
    rw [map_zero]
    exact Prod.ext hB hC
  · intro z
    change g ((stack n).symm (stack n (z,0))).1 + ((stack n).symm (stack n (z,0))).2 • v = _
    simp

lemma oriented_germ {g : E n → E (n+1)} {U : Set (E n)}
    (hu : U ∈ 𝓝 0) (hg : ContDiffOn ℝ ∞ g U)
    (hi : Injective (fderiv ℝ g 0)) :
    ∃ (V : Set (E (n+1))) (F : E (n+1) → E (n+1)), V ∈ 𝓝 0 ∧ ContDiffOn ℝ ∞ F V ∧
      0 < LinearMap.det (fderiv ℝ F 0).toLinearMap ∧ ∀ z, F (stack n (z,0)) = g z := by
  obtain ⟨V,F,hV,hF,hI,hG⟩ := ambient_germ hu hg hi
  rcases ((Motion.det_ne_zero _).mp hI).lt_or_gt with h | h
  · have hr := (reverse n).toContinuousLinearEquiv.contDiff (n := ∞)
    refine ⟨reverse n ⁻¹' V,F ∘ reverse n,?_,hF.comp hr.contDiffOn (mapsTo_preimage _ _),?_,?_⟩
    · exact hr.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hV)
    · rw [det_reverse (hF.contDiffAt hV)]
      exact neg_pos.mpr h
    · intro z
      rw [comp_apply,reverse_stack,hG]
  · exact ⟨V,F,hV,hF,h,hG⟩


namespace Motion

variable [NeZero n]

lemma hypersurface {s : Set (E (n+1))} (hs : IsClosed s)
    {g : E n → E (n+1)} {U : Set (E n)} (hu : U ∈ 𝓝 0) (hg : ContDiffOn ℝ ∞ g U)
    (hi : Injective (fderiv ℝ g 0)) (hc : g 0 ∉ s) :
    ∃ A : Motion (n+1), (∀ᶠ z in 𝓝 (0 : E n), A.map (g 0 + stack n (z,0)) = g z) ∧
      ∀ x ∈ s, A.map =ᶠ[𝓝 x] id := by
  let _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr
    (by have := NeZero.ne n; omega)
  obtain ⟨V,F,hV,hF,hP,hG⟩ := oriented_germ hu hg hi
  let T := fun x : E (n+1) => x - g 0
  have ht : T (g 0) = 0 := sub_self _
  have hT : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have hf : (F ∘ T) (g 0) = g 0 := by
    rw [comp_apply,ht]
    simpa using hG 0
  have hd : fderiv ℝ (F ∘ T) (g 0) = fderiv ℝ F 0 := by
    have h₁ : HasFDerivAt T (ContinuousLinearMap.id ℝ _) (g 0) :=
      (hasFDerivAt_id _).sub_const _
    have h₂ : HasFDerivAt F (fderiv ℝ F 0) (T (g 0)) := by
      rw [ht]
      exact ((hF.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt
    exact (h₂.comp (g 0) h₁).fderiv
  obtain ⟨A,hA,hfix⟩ := fix_others hs hc hf
    (hT.continuous.continuousAt.preimage_mem_nhds (t := V) (by rw [ht]; exact hV))
    (hF.comp hT.contDiffOn (mapsTo_preimage _ _)) (by rw [hd]; exact hP)
  refine ⟨A,?_,hfix⟩
  have hw : Tendsto (fun z => g 0 + stack n (z,0)) (𝓝 0) (𝓝 (g 0)) := by
    have h : Continuous (fun z => g 0 + stack n (z,0)) := by fun_prop
    simpa using h.continuousAt (x := 0) |>.tendsto
  filter_upwards [hw.eventually hA] with z hz
  rw [hz,comp_apply,show T (g 0 + stack n (z,0)) = stack n (z,0) from add_sub_cancel_left _ _,hG]

/-- Match finitely many parametrized regular hypersurface germs by one
smooth automorphism. There is no assumption on global injectivity of
the hypersurfaces and no compatibility of tangent orientations. -/
theorem match_germs {ι : Type} [Fintype ι] {x : ι → E (n+1)} {f : ι → E n → E (n+1)}
    (hx : Injective x) (hf : Injective (fun i => f i 0))
    {U : Set (E n)} (hu : U ∈ 𝓝 0) (hs : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hd : ∀ i, Injective (fderiv ℝ (f i) 0)) :
    ∃ A : Motion (n+1), ∀ i, ∀ᶠ z in 𝓝 (0 : E n), A.map (x i + stack n (z,0)) = f i z := by
  classical
  let _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr
    (by have := NeZero.ne n; omega)
  suffices ∀ I : Finset ι, ∃ A : Motion (n+1), (∀ i, A.map (x i) = f i 0) ∧
      (∀ i ∈ I, ∀ᶠ z in 𝓝 (0 : E n), A.map (x i + stack n (z,0)) = f i z) by
    obtain ⟨A,_,h⟩ := this Finset.univ
    exact ⟨A,fun i => h i (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨A,hA⟩ := match_points hx hf
    exact ⟨A,hA,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A,hA,hA'⟩ := ih
    let g := A.map.symm ∘ f i
    have hg : g 0 = x i := A.map.symm_apply_eq.mpr (hA i).symm
    have hg' : ContDiffOn ℝ ∞ g U := A.inverse.comp_contDiffOn (hs i)
    have hg'' : Injective (fderiv ℝ g 0) := by
      rw [fderiv_comp 0 (A.inverse.differentiable (by simp) _)
        (((hs i).contDiffAt hu).differentiableAt (by simp))]
      exact (A.symm.derivative _).comp (hd i)
    let s := x '' {j | j ≠ i}
    have hn : g 0 ∉ s := by
      rw [hg]
      rintro ⟨j,hj,he⟩
      exact hj (hx he)
    obtain ⟨B,hB,hfix⟩ := hypersurface ((Set.toFinite {j | j ≠ i}).image x).isClosed hu hg' hg'' hn
    rw [hg] at hB
    refine ⟨B.trans A,?_,?_⟩
    · intro j
      have hh : B.map (x j) = x j := by
        by_cases hj : j = i
        · subst j
          simpa [hg] using hB.self_of_nhds
        · exact (hfix _ ⟨j,hj,rfl⟩).eq_of_nhds
      exact (congrArg A.map hh).trans (hA j)
    · intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        filter_upwards [hB] with z hz
        exact (congrArg A.map hz).trans (A.map.apply_symm_apply _)
      · have hn' : j ≠ i := fun e => hi (e ▸ h)
        have hw : Tendsto (fun z => x j + stack n (z,0)) (𝓝 0) (𝓝 (x j)) := by
          have h' : Continuous (fun z => x j + stack n (z,0)) := by fun_prop
          simpa using h'.continuousAt (x := 0) |>.tendsto
        filter_upwards [hA' j h,hw.eventually (hfix _ ⟨j,hn',rfl⟩)] with z hz hz'
        exact (congrArg A.map hz').trans hz

end Motion

end TwoLink.External.Polar
