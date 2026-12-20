module

public import TwoLink.External.FrameGerm
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import TwoLink.External.Glue

/-!
# Uniform radius and global parametrization of a product tube

The thickening is an immersion on a neighborhood of the zero section.
Local injectivity near the diagonal, and separation off it, give a
uniformly injective smaller neighborhood. The final radial
reparametrization covers an open normal ball by Euclidean space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {m : ℕ}

abbrev Domain (m : ℕ := 2) := Sphere m × E (5-m)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]

lemma local_inj {g : (Domain m) → Y} {x : (Domain m)}
    (h : IsImmersionAt (model m) (𝓡 5) ∞ g x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn g U := by
  refine ⟨h.domChart.source,h.domChart.open_source,h.mem_domChart_source,?_⟩
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (g z) = h.equiv (h.domChart z,0) := by
    have hz' : z ∈ (h.domChart.extend (model m)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend (model m)).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend (model m)).left_inv hz'] at hh
    exact hh
  intro y hy z hz h'
  have hh := h.equiv.injective ((he y hy).symm.trans ((congrArg h.codChart h').trans (he z hz)))
  exact h.domChart.injOn hy hz (congrArg Prod.fst hh)

lemma open_map {g : (Domain m) → Y} (h : IsImmersion (model m) (𝓡 5) ∞ g)
    (hdim : m ≤ 5 := by decide) : IsOpenMap g := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let h := h.isImmersionAt x
  let A : (E m × E (5-m)) →L[ℝ] E 5 :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hi : Injective A := fun _ _ e => congrArg Prod.fst (h.equiv.injective e)
  have hs : Surjective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) ?_).mp hi
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (g z) = A (h.domChart z) := by
    have hz' : z ∈ (h.domChart.extend (model m)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend (model m)).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend (model m)).left_inv hz'] at hh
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

variable [IsManifold (𝓡 5) ∞ Y]

lemma immersion {g : (Domain m) → Y} {x : (Domain m)}
    (hs : ∀ᶠ z in 𝓝 x, ContMDiffAt (model m) (𝓡 5) ∞ g z)
    (hd : Injective (mfderiv (model m) (𝓡 5) g x)) :
    IsImmersionAt (model m) (𝓡 5) ∞ g x := by
  refine NormalForm.immersion ?_ ?_ hs
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hd) ?_
  · simp [ModelWithCorners.IsInteriorPoint,model]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩

variable [T2Space Y]

omit [IsManifold (𝓡 5) ∞ Y] in
lemma uniform_inj {g : (Domain m) → Y} {K : Set (Domain m)} (hc : IsCompact K) (hi : InjOn g K)
    (hm : ∀ x ∈ K, IsImmersionAt (model m) (𝓡 5) ∞ g x) :
    ∃ W, K ⊆ W ∧ IsOpen W ∧ InjOn g W := by
  let P := {z : (Domain m) × (Domain m) | g z.1 = g z.2 → z.1 = z.2}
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


omit [IsManifold (𝓡 5) ∞ Y] in
lemma uniform_radius {g : (Domain m) → Y} {U : Set Y} (ho : IsOpen U)
    (hu : ∀ x : Sphere m, g (x,0) ∈ U) (hi : Injective (fun x : Sphere m => g (x,0)))
    (hm : ∀ x : Sphere m, IsImmersionAt (model m) (𝓡 5) ∞ g (x,0)) :
    ∃ r : ℝ, 0 < r ∧ InjOn g (univ ×ˢ ball 0 r) ∧
      ∀ q ∈ univ ×ˢ ball (0 : E (5-m)) r, IsImmersionAt (model m) (𝓡 5) ∞ g q ∧ g q ∈ U := by
  let K : Set (Domain m) := univ ×ˢ {0}
  have hc : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hk : InjOn g K := by
    rintro ⟨x,u⟩ ⟨_,hx⟩ ⟨y,v⟩ ⟨_,hy⟩ h
    change u = 0 at hx
    change v = 0 at hy
    subst u v
    exact Prod.ext (hi h) rfl
  have hk' : ∀ q ∈ K, IsImmersionAt (model m) (𝓡 5) ∞ g q := by
    rintro ⟨x,u⟩ ⟨_,hx⟩
    change u = 0 at hx
    subst u
    exact hm x
  obtain ⟨W,hw,hw',hi'⟩ := uniform_inj hc hk hk'
  let V := W ∩ {z | IsImmersionAt (model m) (𝓡 5) ∞ g z} ∩ interior (g ⁻¹' U)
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
  have hh : univ ×ˢ ball (0 : E (5-m)) r ⊆ V := fun z hz => hAB ⟨ha hz.1,hs hz.2⟩
  exact ⟨r,hr,hi'.mono fun _ hz => (hh hz).1.1,
    fun _ hz => ⟨(hh hz).1.2,(interior_subset (s := g ⁻¹' U) (hh hz).2)⟩⟩

def compress (r : ℝ) (x : (Domain m)) :=
  (x.1,OpenPartialHomeomorph.univBall (0 : E (5-m)) r x.2)

lemma compress_smooth (r : ℝ) : ContMDiff (model m) (model m) ∞ (compress (m := m) r) :=
  contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)

lemma compress_range {r : ℝ} (hr : 0 < r) (x : (Domain m)) :
    compress r x ∈ univ ×ˢ ball (0 : E (5-m)) r := by
  refine ⟨mem_univ _,?_⟩
  rw [← OpenPartialHomeomorph.univBall_target 0 hr]
  exact (OpenPartialHomeomorph.univBall (0 : E (5-m)) r).map_source (by simp)

def expand (r : ℝ) (x : (Domain m)) :=
  (x.1,(OpenPartialHomeomorph.univBall (0 : E (5-m)) r).symm x.2)

lemma expand_compress (r : ℝ) : LeftInverse (expand (m := m) r) (compress r) := by
  intro x
  exact Prod.ext rfl ((OpenPartialHomeomorph.univBall (0 : E (5-m)) r).left_inv (by simp))

lemma compress_deriv {r : ℝ} (hr : 0 < r) (x : (Domain m)) :
    Injective (mfderiv (model m) (model m) (compress r) x) := by
  have hs : ContMDiffAt (model m) (model m) ∞ (expand r) (compress r x) := by
    have hd : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0 : E (5-m)) r).symm
        (compress r x).2 := OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (compress_range hr x).2)
    exact contMDiffAt_fst.prodMk (hd.contMDiffAt.comp _ contMDiffAt_snd)
  have h : IsDiffImmersionAt (model m) (model m) (compress r) x := by
    apply IsDiffImmersionAt.of_comp ((compress_smooth r x).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    have hi : IsDiffImmersionAt (model m) (model m) id x := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact hi.congr (Eventually.of_forall (expand_compress r))
  exact h.mfderiv_injective


/-- A transverse field gives an open parametrized tube in any prescribed
open neighborhood of the sphere. -/
theorem product_tube {f : Sphere m → Y} (hf : IsSmoothEmbedding (𝓡 m) (𝓡 5) ∞ f)
    (T : Transverse f) {U : Set Y} (ho : IsOpen U) (hu : ∀ x, f x ∈ U)
    (hdim : m ≤ 5 := by decide) :
    ∃ g : (Domain m) → Y, IsSmoothEmbedding (model m) (𝓡 5) ∞ g ∧
      (∀ x, g (x,0) = f x) ∧ ∀ z, g z ∈ U := by
  obtain ⟨a,ha,⟨G⟩⟩ := Germ.exists_positive T hf.contMDiff
  have hm (x : Sphere m) := immersion (G.smooth x) (G.derivative x (ha x))
  have hi : Injective (fun x : Sphere m => G.map (x,0)) := by
    simpa only [G.core] using hf.isEmbedding.injective
  obtain ⟨r,hr,hI,h⟩ := uniform_radius ho (fun x => by rw [G.core]; exact hu x) hi hm
  have hs (z : (Domain m)) := (h _ (compress_range hr z)).1
  have hd : ContMDiff (model m) (𝓡 5) ∞ (G.map ∘ compress r) :=
    fun z => (hs z).contMDiffAt.comp z (compress_smooth r z)
  have him : IsImmersion (model m) (𝓡 5) ∞ (G.map ∘ compress r) := by
    apply immersion_of_pointwise
    intro z
    refine immersion (Eventually.of_forall hd) ?_
    rw [mfderiv_comp z ((hs z).contMDiffAt.mdifferentiableAt (by simp))
      ((compress_smooth r z).mdifferentiableAt (by simp))]
    exact ((hs z).mfderiv_injective (by simp)).comp (compress_deriv hr z)
  have hgi : Injective (G.map ∘ compress r) := fun x y he =>
    (expand_compress (m := m) r).injective (hI (compress_range hr x) (compress_range hr y) he)
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hd.continuous hgi
    (open_map him hdim)
  exact ⟨_,⟨him,he.isEmbedding⟩,fun x => by simp [compress,G.core],
    fun z => (h _ (compress_range hr z)).2⟩

section Filling

open Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
  {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X} {F : V.Filling L}

def sphereMap (s : F.Embedded) (x : S) : V.Y := (s.map x).val.val

theorem tube (s : F.Embedded) (T : Transverse (sphereMap s)) :
    Nonempty (Cobordism.Filling.Tube s) := by
  let _ : T2Space V.Y := V.hausdorff
  let _ : IsManifold (𝓡 5) ∞ V.Y := V.smooth
  have h (x : S) : sphereMap s x ∈ interior V.region ∩ GP.clear F :=
    ⟨s.inside x,(GP.outside_iff F).mpr (s.map x).property⟩
  obtain ⟨g,hg,hc,hu⟩ := product_tube s.smooth T
    (isOpen_interior.inter (GP.clear_open F)) h
  exact ⟨⟨g,hg,hc,fun p => (hu p).1,fun p => (GP.outside_iff F).mp (hu p).2⟩⟩

end Filling

end TwoLink.External.FrameTube
