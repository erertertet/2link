module

public import TwoLink.External.CurveJoin
public import TwoLink.External.NormalForm

/-!
# A rectangular chart across the interior of a smooth slit

At an interior point of a compact embedded arc choose local coordinates
in which the parameter is the first coordinate. Compactness allows the
rectangle to be chosen disjoint from all distant portions of the arc.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Slit

open Set Function Filter Topology Metric Manifold NormalForm
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] {γ : ℝ → X} {L t : ℝ}

section Smooth

variable [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

theorem straight (hγ : ∀ u, RegularAt γ u) (t : ℝ) :
    ∃ (u : X → ℝ × ℝ) (v : ℝ × ℝ → X),
      Change (𝓡 2) 𝓘(ℝ,ℝ × ℝ) u v (γ t) (t,0) ∧
      ∀ᶠ s in 𝓝 t, u (γ s) = (s,0) := by
  let g := extChartAt (𝓡 2) (γ t) ∘ γ
  have hc := Change.chart (L := 𝓡 2) (x := γ t) (by simp [ModelWithCorners.IsInteriorPoint])
  have hs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ g s := by
    filter_upwards [(hγ t).1.continuousAt.eventually hc.forward] with s h
    exact contMDiffAt_iff_contDiffAt.mp (h.comp s (hγ s).1)
  let d := fderiv ℝ g t
  have hd : d.HasLeftInverse := by
    apply ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    have hi := (hγ t).2
    rw [mfderiv,ite_eq_left ((hγ t).1.mdifferentiableAt (by simp)),
      fderivWithin_of_mem_nhds (by simp)] at hi
    intro x y h
    apply (tangentSpaceCastModel 𝓘(ℝ,ℝ) t).symm.injective
    apply hi
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (tangentSpaceCastModel (𝓡 2) (γ t)).symm h
  have hr := Submodule.finrank_add_eq_of_isCompl hd.isCompl_complement
  rw [LinearMap.finrank_range_of_inj hd.injective,Module.finrank_self,finrank_euclideanSpace_fin] at hr
  let e : hd.complement ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_self]; omega)
  let E := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  have hE : ∀ s : ℝ, E (s,0) = (s,0) := fun s => Prod.ext rfl (map_zero e)
  obtain ⟨φ,ψ,hφ,hg⟩ := transverse hs
    ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt) hd
  have h := (hc.trans hφ).trans (Change.linear E (t,0))
  rw [hE] at h
  refine ⟨_,_,h,?_⟩
  filter_upwards [hg] with s hs
  exact (congrArg E hs).trans (hE s)

end Smooth

variable [T2Space X]

lemma isolate (hg : Continuous γ) (hi : InjOn γ (Icc 0 L)) (ht : t ∈ Ioo 0 L)
    {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 t, P u) :
    ∀ᶠ z in 𝓝 (γ t), ∀ u ∈ Icc 0 L, γ u = z → P u := by
  obtain ⟨W,hw,ho,htw⟩ := _root_.mem_nhds_iff.mp h
  have hc := ((isCompact_Icc : IsCompact (Icc (0:ℝ) L)).inter_right ho.isClosed_compl).image hg
  have hn : γ t ∉ γ '' (Icc 0 L ∩ Wᶜ) := by
    rintro ⟨u,⟨hu,hw'⟩,he⟩
    exact hw' ((hi hu (Ioo_subset_Icc_self ht) he).symm ▸ htw)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with z hz u hu he
  exact hw (by by_contra h'; exact hz ⟨u,⟨hu,h'⟩,he⟩)


structure Rect (γ : ℝ → X) (L : ℝ) (S : Set X) (t : ℝ)
    (v : ℝ × ℝ → X) (B : Set (ℝ × ℝ)) : Prop where
  center : B ∈ 𝓝 (t,0)
  convex : Convex ℝ B
  continuous : ContinuousOn v B
  inside : MapsTo v B S
  axis : ∀ s, (s,0) ∈ B → v (s,0) = γ s
  slit : ∀ z ∈ B, v z ∈ γ '' Icc 0 L ↔ z.2 = 0
  range : v '' B ∈ 𝓝 (γ t)

theorem rect [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X] (hγ : ∀ u, RegularAt γ u)
    (hi : InjOn γ (Icc 0 L)) {S : Set X} (ht : t ∈ Ioo 0 L) (hS : S ∈ 𝓝 (γ t)) :
    ∃ v B, Rect γ L S t v B := by
  obtain ⟨u,v,hu,h⟩ := straight hγ t
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ x).1.continuousAt
  have his := isolate hg hi ht h
  have hv : ∀ᶠ s in 𝓝 t, v (s,0) = γ s := by
    filter_upwards [hg.continuousAt.eventually hu.left,h] with s h₁ h₂
    rwa [← h₂]
  have hh : ∀ᶠ z in 𝓝 (t,(0:ℝ)), ContinuousAt v z ∧ v z ∈ S ∧
      v (z.1,0) = γ z.1 ∧ z.1 ∈ Ioo 0 L ∧ u (v z) = z ∧
      ∀ s ∈ Icc 0 L, γ s = v z → u (γ s) = (s,0) := by
    filter_upwards [hu.backward,hu.symm.tends.eventually hS,
      continuousAt_fst.eventually hv,continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht),
      hu.right,hu.symm.tends.eventually his] with z h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁.continuousAt,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨v,ball (t,0) r,ball_mem_nhds _ hr,convex_ball _ _,
    fun _ hz => (hsub hz).1.continuousWithinAt,fun _ hz => (hsub hz).2.1,
    fun _ hz => (hsub hz).2.2.1,?_,?_⟩
  · rintro ⟨a,b⟩ hz
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := hsub hz
    constructor
    · rintro ⟨s,hs,he⟩
      have h' := h₄ s hs he
      rw [he,h₃] at h'
      exact congrArg Prod.snd h'
    · intro h'
      change b = 0 at h'
      subst b
      exact ⟨a,Ioo_subset_Icc_self h₂,h₁.symm⟩
  · filter_upwards [hu.tends.eventually (ball_mem_nhds _ hr),hu.left] with z hz he
    exact ⟨_,hz,he⟩

end TwoLink.External.Curve.Slit
