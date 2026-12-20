module

public import TwoLink.External.ComplementBundle
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Uniform tubular radius

Shrinking a compact zero section to one common radius uses only point set
topology. Local injectivity handles the diagonal in the square of the zero
section, while injectivity of the link handles the rest of that square.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.TubeRadius

open scoped Topology

section Compact

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- On an open patch the ambient map is injective and sends open subsets
to open subsets. -/
def Patch (f : X → Y) (U : Set X) : Prop :=
  IsOpen U ∧ Set.InjOn f U ∧ ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)

theorem uniform_patch [T2Space Y] {K : Set X} (hk : IsCompact K)
    (hc : Continuous f) (hi : Set.InjOn f K)
    (hl : ∀ x ∈ K, ∃ U, x ∈ U ∧ Patch f U) :
    ∃ W, K ⊆ W ∧ Patch f W := by
  let P := {q : X × X | f q.1 = f q.2 → q.1 = q.2}
  have hP : K ×ˢ K ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : f x = f y
    · obtain rfl := (show x = y from hi hx hy h)
      obtain ⟨V,hx',ho,hi',_⟩ := hl x hx
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        ((ho.prod ho).mem_nhds ⟨hx',hx'⟩)
        (fun _ hz => fun he => hi' hz.1 hz.2 he))
    · have ho := isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (ho.mem_nhds (show f x ≠ f y from h)) fun _ hne he => (hne he).elim)
  obtain ⟨U,V,hu,hv,hku,hkv,huv⟩ := generalized_tube_lemma hk hk isOpen_interior hP
  let S := ⋃ W ∈ {W | Patch f W}, W
  have hs : IsOpen S := isOpen_biUnion fun _ hw => hw.1
  have hks : K ⊆ S := by
    intro x hx
    obtain ⟨W,hm,hw⟩ := hl x hx
    exact Set.mem_iUnion₂.mpr ⟨W,hw,hm⟩
  refine ⟨(U ∩ V) ∩ S,fun x hx => ⟨⟨hku hx,hkv hx⟩,hks hx⟩,
    (hu.inter hv).inter hs,?_,?_⟩
  · intro x hx y hy h
    exact (interior_subset (huv (show (x,y) ∈ U ×ˢ V from ⟨hx.1.1,hy.1.2⟩))) h
  · intro R hr hor
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨W,hw,hm⟩ := Set.mem_iUnion₂.mp (hr hx).2
    exact ⟨f '' (W ∩ R), Set.image_mono Set.inter_subset_right,
      hw.2.2 _ Set.inter_subset_left (hw.1.inter hor),⟨x,⟨hm,hx⟩,rfl⟩⟩

end Compact

variable {A : Type} [MetricSpace A] (P : A → Submodule ℝ (E 4))

abbrev Total := {p : A × E 4 // p.2 ∈ P p.1}

def zeroSection (a : A) : Total P := ⟨(a,0),zero_mem _⟩

def shrink (δ : ℝ) (v : E 4) : E 4 := δ • (Homeomorph.unitBall v).val

omit [MetricSpace A] in
theorem shrink_mem {δ : ℝ} (h : 0 < δ) (v : E 4) (a : A) :
    shrink δ v ∈ P a ↔ v ∈ P a := by
  rw [shrink, (P a).smul_mem_iff h.ne', Homeomorph.unitBall_apply_coe,
    OpenPartialHomeomorph.univUnitBall_apply, (P a).smul_mem_iff (by positivity)]

theorem shrink_small {δ : ℝ} (h : 0 < δ) (v : E 4) : ‖shrink δ v‖ < δ := by
  have hu := (Homeomorph.unitBall v).property
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [shrink,norm_smul,Real.norm_of_nonneg h.le]
  exact (mul_lt_mul_of_pos_left hu h).trans_eq (mul_one _)

def scale {δ : ℝ} (h : 0 < δ) (x : Total P) : Total P :=
  ⟨(x.val.1,shrink δ x.val.2),(shrink_mem P h _ _).mpr x.property⟩

theorem scale_open {δ : ℝ} (h : 0 < δ) : Topology.IsOpenEmbedding (scale P h) := by
  have h₁ : Topology.IsOpenEmbedding (shrink δ) :=
    (Homeomorph.smulOfNeZero δ h.ne').isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  let g : A × E 4 → A × E 4 := Prod.map id (shrink δ)
  have hg : Topology.IsOpenEmbedding g := Topology.IsOpenEmbedding.id.prodMap h₁
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (hg.continuous.comp continuous_subtypeVal).subtype_mk _
  · intro x y he
    exact Subtype.ext (hg.injective (congrArg Subtype.val he))
  · intro U hu
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
    have hs : scale P h '' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' (g '' W) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.val,hy,rfl⟩
      · rintro ⟨y,hy,he⟩
        have hx := x.property
        rw [← he] at hx
        exact ⟨⟨y,(shrink_mem P h _ _).mp hx⟩,hy,Subtype.ext he⟩
    rw [hs]
    exact (hg.isOpenMap _ hw).preimage continuous_subtypeVal

theorem globalize [CompactSpace A] {f : Total P → E 4}
    (hc : Continuous f) (hi : Function.Injective (f ∘ zeroSection P))
    (hl : ∀ a : A, ∃ U, zeroSection P a ∈ U ∧ Patch f U) :
    ∃ g : Total P → E 4, Topology.IsOpenEmbedding g ∧
      ∀ a, g (zeroSection P a) = f (zeroSection P a) := by
  have hz : Continuous (zeroSection P) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  have hinj : Set.InjOn f (Set.range (zeroSection P)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact congrArg (zeroSection P) (hi h)
  have hk := isCompact_range hz
  obtain ⟨W,hW,ho,hw,hop⟩ := uniform_patch hk hc hinj (by rintro _ ⟨a,rfl⟩; exact hl a)
  obtain ⟨δ,hδ,ht⟩ := hk.exists_thickening_subset_open ho hW
  have hscale (x : Total P) : scale P hδ x ∈ W := by
    apply ht
    apply Metric.mem_thickening_iff.mpr
    refine ⟨zeroSection P x.val.1, ⟨_,rfl⟩, ?_⟩
    rw [Subtype.dist_eq,Prod.dist_eq]
    change max (dist x.val.1 x.val.1) (dist (shrink δ x.val.2) 0) < δ
    rw [dist_self,dist_zero_right,max_lt_iff]
    exact ⟨hδ,shrink_small hδ _⟩
  have hs := scale_open P hδ
  refine ⟨f ∘ scale P hδ, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp hs.continuous) (fun x y h => hs.injective (hw (hscale x) (hscale y) h)) ?_, ?_⟩
  · intro U hu
    rw [Set.image_comp]
    exact hop _ (Set.image_subset_iff.mpr fun x _ => hscale x) (hs.isOpenMap _ hu)
  · intro a
    exact congrArg f (Subtype.ext (Prod.ext rfl (by simp [scale,zeroSection,shrink])))

end TwoLink.External.TubeRadius
