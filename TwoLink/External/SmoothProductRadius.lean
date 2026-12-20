module

public import TwoLink.External.SmoothProductExpand
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import TwoLink.External.Glue

/-!
# Uniform normal radius in four dimensions

Use the compact zero-section argument of FrameRadius for two normal
coordinates and a four-dimensional target. A prescribed open target
keeps the tubes of distinct components disjoint.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.SmoothProduct

open Set Filter Topology Function Metric Manifold SurgerySpace ProductTube
open scoped ContDiff Manifold

lemma local_inj {g : Tube → Sphere 4} {x : Tube}
    (h : IsImmersionAt M (𝓡 4) ∞ g x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn g U := by
  refine ⟨h.domChart.source,h.domChart.open_source,h.mem_domChart_source,?_⟩
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (g z) = h.equiv (h.domChart z,0) := by
    have hz' : z ∈ (h.domChart.extend M).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend M).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend M).left_inv hz'] at hh
    exact hh
  intro y hy z hz h'
  have hh := h.equiv.injective ((he y hy).symm.trans ((congrArg h.codChart h').trans (he z hz)))
  exact h.domChart.injOn hy hz (congrArg Prod.fst hh)

lemma open_map {g : Tube → Sphere 4} (h : IsImmersion M (𝓡 4) ∞ g) : IsOpenMap g := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let h := h.isImmersionAt x
  let A : (E 2 × E 2) →L[ℝ] E 4 :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hi : Injective A := fun _ _ e => congrArg Prod.fst (h.equiv.injective e)
  have hs : Surjective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) ?_).mp hi
    simp [Module.finrank_prod]
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (g z) = A (h.domChart z) := by
    have hz' : z ∈ (h.domChart.extend M).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend M).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend M).left_inv hz'] at hh
    exact hh
  have ho := A.isOpenMap hs _ (h.domChart.symm.isOpen_inter_preimage hU)
  have hm : h.codChart (g x) ∈ A '' (h.domChart.target ∩ h.domChart.symm ⁻¹' U) :=
    ⟨h.domChart x,⟨h.domChart.map_source h.mem_domChart_source,
      by simpa [h.domChart.left_inv h.mem_domChart_source] using hx⟩,(he x h.mem_domChart_source).symm⟩
  have hn := (h.codChart.continuousAt h.mem_codChart_source).preimage_mem_nhds
    (ho.mem_nhds hm)
  filter_upwards [hn,h.codChart.open_source.mem_nhds h.mem_codChart_source] with y hy hy'
  obtain ⟨u,⟨hu,hu'⟩,hh⟩ := hy
  have hd := h.domChart.map_target hu
  refine ⟨h.domChart.symm u,hu',h.codChart.injOn (h.source_subset_preimage_source hd) hy' ?_⟩
  rw [he _ hd,h.domChart.right_inv hu,hh]

lemma uniform_inj {g : Tube → Sphere 4} {K : Set Tube} (hc : IsCompact K) (hi : InjOn g K)
    (hm : ∀ x ∈ K, IsImmersionAt M (𝓡 4) ∞ g x) :
    ∃ W, K ⊆ W ∧ IsOpen W ∧ InjOn g W := by
  let P := {z : Tube × Tube | g z.1 = g z.2 → z.1 = z.2}
  have hP : K ×ˢ K ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : g x = g y
    · obtain rfl := (show x = y from hi hx hy h)
      obtain ⟨U,ho,hu,hU⟩ := local_inj (hm x hx)
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((ho.prod ho).mem_nhds ⟨hu,hu⟩)
        (fun _ hz => hU hz.1 hz.2))
    · have h₁ : ContinuousAt (g ∘ Prod.fst) (x,y) :=
        (hm x hx).continuousAt.comp (f := Prod.fst) continuousAt_fst
      have h₂ : ContinuousAt (g ∘ Prod.snd) (x,y) :=
        (hm y hy).continuousAt.comp (f := Prod.snd) continuousAt_snd
      exact mem_interior_iff_mem_nhds.mpr
        (mem_of_superset ((h₁.prodMk_nhds h₂)
          (isClosed_diagonal.isOpen_compl.mem_nhds h)) fun _ hz he => (hz he).elim)
  obtain ⟨U,W,hu,hw,hU,hW,hs⟩ := generalized_tube_lemma hc hc isOpen_interior hP
  exact ⟨U ∩ W,subset_inter hU hW,hu.inter hw,fun x hx y hy =>
    interior_subset (hs (show (x,y) ∈ U ×ˢ W from ⟨hx.1,hy.2⟩))⟩

lemma uniform_radius {g : Tube → Sphere 4} {U : Set (Sphere 4)} (ho : IsOpen U)
    (hu : ∀ x : Sphere 2, g (x,0) ∈ U) (hi : Injective (fun x : Sphere 2 => g (x,0)))
    (hm : ∀ x : Sphere 2, IsImmersionAt M (𝓡 4) ∞ g (x,0)) :
    ∃ r : ℝ, 0 < r ∧ InjOn g (univ ×ˢ ball 0 r) ∧
      ∀ q ∈ univ ×ˢ ball (0 : E 2) r, IsImmersionAt M (𝓡 4) ∞ g q ∧ g q ∈ U := by
  let K : Set Tube := univ ×ˢ {0}
  have hc : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hk : InjOn g K := by
    rintro ⟨x,u⟩ ⟨_,hx⟩ ⟨y,v⟩ ⟨_,hy⟩ h
    change u = 0 at hx
    change v = 0 at hy
    subst u v
    exact Prod.ext (hi h) rfl
  have hk' : ∀ q ∈ K, IsImmersionAt M (𝓡 4) ∞ g q := by
    rintro ⟨x,u⟩ ⟨_,hx⟩
    change u = 0 at hx
    subst u
    exact hm x
  obtain ⟨W,hw,hw',hi'⟩ := uniform_inj hc hk hk'
  let V := W ∩ {z | IsImmersionAt M (𝓡 4) ∞ g z} ∩ interior (g ⁻¹' U)
  have hv : IsOpen V := (hw'.inter IsOpen.isImmersionAt).inter isOpen_interior
  have hsub : K ⊆ V := by
    rintro ⟨x,u⟩ ⟨_,hx⟩
    change u = 0 at hx
    subst u
    exact ⟨⟨hw ⟨mem_univ _,mem_singleton 0⟩,hm x⟩,mem_interior_iff_mem_nhds.mpr
      ((hm x).continuousAt.preimage_mem_nhds (ho.mem_nhds (hu x)))⟩
  obtain ⟨A,B,_,hB,ha,hb,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hv hsub
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hb (mem_singleton 0)))
  have hh : univ ×ˢ ball (0 : E 2) r ⊆ V := fun z hz => hAB ⟨ha hz.1,hs hz.2⟩
  exact ⟨r,hr,hi'.mono fun _ hz => (hh hz).1.1,
    fun _ hz => ⟨(hh hz).1.2,(interior_subset (s := g ⁻¹' U) (hh hz).2)⟩⟩

def compress (r : ℝ) (x : Tube) :=
  (x.1,OpenPartialHomeomorph.univBall (0 : E 2) r x.2)

lemma compress_smooth (r : ℝ) : ContMDiff M M ∞ (compress r) :=
  contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)

lemma compress_range {r : ℝ} (hr : 0 < r) (x : Tube) :
    compress r x ∈ univ ×ˢ ball (0 : E 2) r := by
  refine ⟨mem_univ _,?_⟩
  rw [← OpenPartialHomeomorph.univBall_target 0 hr]
  exact (OpenPartialHomeomorph.univBall (0 : E 2) r).map_source (by simp)

def undo (r : ℝ) (x : Tube) :=
  (x.1,(OpenPartialHomeomorph.univBall (0 : E 2) r).symm x.2)

lemma undo_compress (r : ℝ) : LeftInverse (undo r) (compress r) := by
  intro x
  exact Prod.ext rfl ((OpenPartialHomeomorph.univBall (0 : E 2) r).left_inv (by simp))

lemma compress_deriv {r : ℝ} (hr : 0 < r) (x : Tube) :
    Injective (mfderiv M M (compress r) x) := by
  have hs : ContMDiffAt M M ∞ (undo r) (compress r x) := by
    have hd : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0 : E 2) r).symm
        (compress r x).2 := OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (compress_range hr x).2)
    exact contMDiffAt_fst.prodMk (hd.contMDiffAt.comp _ contMDiffAt_snd)
  have h : IsDiffImmersionAt M M (compress r) x := by
    apply IsDiffImmersionAt.of_comp ((compress_smooth r x).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    have hi : IsDiffImmersionAt M M id x := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact hi.congr (Eventually.of_forall (undo_compress r))
  exact h.mfderiv_injective

lemma thicken {g : Tube → Sphere 4} {f : Sphere 2 → Sphere 4}
    {U : Set (Sphere 4)} (ho : IsOpen U) (hu : ∀ x, f x ∈ U)
    (hi : Injective f) (hg : ∀ x, g (x,0) = f x)
    (hm : ∀ x, IsImmersionAt M (𝓡 4) ∞ g (x,0)) :
    ∃ j : Tube → Sphere 4, IsSmoothEmbedding M (𝓡 4) ∞ j ∧
      (∀ x, j (x,0) = f x) ∧ ∀ z, j z ∈ U := by
  have hi : Injective (fun x : Sphere 2 => g (x,0)) := by simpa only [hg] using hi
  obtain ⟨r,hr,hI,h⟩ := uniform_radius ho (fun x => by rw [hg]; exact hu x) hi hm
  have hs (z : Tube) := (h _ (compress_range hr z)).1
  have hd : ContMDiff M (𝓡 4) ∞ (g ∘ compress r) :=
    fun z => (hs z).contMDiffAt.comp z (compress_smooth r z)
  have him : IsImmersion M (𝓡 4) ∞ (g ∘ compress r) := by
    apply immersion_of_pointwise
    intro z
    refine immersion hd ?_
    rw [mfderiv_comp z ((hs z).contMDiffAt.mdifferentiableAt (by simp))
      ((compress_smooth r z).mdifferentiableAt (by simp))]
    exact ((hs z).mfderiv_injective (by simp)).comp (compress_deriv hr z)
  have hgi : Injective (g ∘ compress r) := fun x y he =>
    (undo_compress r).injective (hI (compress_range hr x) (compress_range hr y) he)
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hd.continuous hgi
    (open_map him)
  exact ⟨_,⟨him,he.isEmbedding⟩,fun x => by simp [compress,hg],
    fun z => (h _ (compress_range hr z)).2⟩

end TwoLink.External.SmoothProduct
