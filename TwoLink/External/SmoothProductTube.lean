module

public import TwoLink.External.SmoothProductRadius
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth simultaneous product neighborhoods of a two-link

The original topological tube gives pairwise disjoint open target sets.
Inside each one use the affine expansion of a smooth transverse field.
The assembled tube is smooth in both directions on each component.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External

open Set Filter Topology Function Manifold SurgerySpace
open scoped ContDiff Manifold

variable {m : ℕ} {L : TwoLink m}

namespace SmoothProduct

open Stereographic ProductTube

theorem component_tube [NeZero m] (a : L.Complement) (i : Fin m)
    {U : Set (Sphere 4)} (ho : IsOpen U) (hu : ∀ x, L.component i x ∈ U) :
    ∃ j : Tube → Sphere 4, IsSmoothEmbedding M (𝓡 4) ∞ j ∧
      (∀ x, j (x,0) = L.component i x) ∧ ∀ z, j z ∈ U := by
  obtain ⟨A,hA,ht⟩ := fields a i
  let f := Stereographic.component a i
  let g := expand f A
  have hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f := by
    intro x
    have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (proj a) (L.component i x) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-a.val))
        (link_mem a (i,x))
    exact hc.comp x (f := L.component i) ((L.smoothEmbedding i).contMDiff x)
  have hs : ContMDiff M (𝓡 4) ∞ g := smooth hf hA
  have hp : ContMDiff (𝓡 4) (𝓡 4) ∞ (proj a).symm := fun _ =>
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-a.val))
      (show _ ∈ (proj a).target by rw [proj_target]; trivial)
  refine thicken (g := (proj a).symm ∘ g) ho hu (L.smoothEmbedding i).isEmbedding.injective ?_ ?_
  · intro x
    rw [comp_apply,show g (x,0) = f x from core f A x]
    exact (proj a).left_inv (link_mem a (i,x))
  · intro x
    have hd : OpenPartialHomeomorph.MDifferentiable (𝓡 4) (𝓡 4) (proj a).symm :=
      (mdifferentiable_chart _).symm
    have hg : g (x,0) ∈ (proj a).target := by rw [proj_target]; trivial
    apply immersion (hp.comp hs)
    rw [mfderiv_comp _ (hd.mdifferentiableAt hg) ((hs _).mdifferentiableAt (by simp))]
    exact (hd.mfderiv_injective hg).comp (square hs ht x)

lemma assemble (T : ProductTube L) (j : Fin m → Tube → Sphere 4)
    (hj : ∀ i, IsSmoothEmbedding M (𝓡 4) ∞ (j i))
    (hs : ∀ i z, j i z ∈ range (T.tubeMap i)) :
    IsOpenEmbedding (fun q : Fin m × Tube => j q.1 q.2) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_prod_of_discrete_left.mpr fun i => (hj i).contMDiff.continuous
  · rintro ⟨i,x⟩ ⟨k,y⟩ he
    change j i x = j k y at he
    by_cases h : i = k
    · subst k
      rw [(hj i).isEmbedding.injective he]
    exact False.elim (disjoint_left.mp (T.tubeDisjoint h) (hs i x) (he.symm ▸ hs k y))
  · intro S hS
    have he : (fun q : Fin m × Tube => j q.1 q.2) '' S =
        ⋃ i, j i '' (Prod.mk i ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨i,x⟩,hx,rfl⟩
        exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
      · intro hy
        obtain ⟨i,x,hx,h⟩ := mem_iUnion.mp hy
        exact ⟨(i,x),hx,h⟩
    rw [he]
    exact isOpen_iUnion fun i => open_map (hj i).isImmersion _
      (hS.preimage (continuous_const.prodMk continuous_id))

end SmoothProduct

theorem smoothProductTube (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ T : ProductTube L, ∀ i, IsSmoothEmbedding (Model 2 1) (𝓡 4) ∞ (T.tubeMap i) := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨a⟩ := complement_nonempty hm L
  obtain ⟨T⟩ := productTube circleTriviality_four m hm L
  choose j hj hz hs using fun i => SmoothProduct.component_tube a i
    (T.tubeOpen i).isOpen_range (fun x => ⟨(x,0),T.zero i x⟩)
  let e := Homeomorph.prodAssoc (Fin m) (Sphere 2) (E 2)
  have hg := (SmoothProduct.assemble T j hj hs).comp e.isOpenEmbedding
  have : Nonempty (Sphere 2) := ⟨pole 2⟩
  exact ⟨⟨hg.toOpenPartialHomeomorph _,rfl,hz⟩,hj⟩

namespace ProductTube

variable (T : ProductTube L) (i : Fin m)

theorem smoothInv (h : IsSmoothEmbedding (Model 2 1) (𝓡 4) ∞ (T.tubeMap i)) :
    ContMDiffOn (𝓡 4) (Model 2 1) ∞
      (fun y => ((T.chart.symm y).1.2,(T.chart.symm y).2)) (range (T.tubeMap i)) := by
  rintro _ ⟨x,rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.iff_comp_isImmersionAt (h.isImmersion.isImmersionAt _)).mpr
  constructor
  · have ht : T.tubeMap i x ∈ T.chart.target :=
      T.chart.map_source (show ((i,x.1),x.2) ∈ T.chart.source by rw [T.source]; trivial)
    have hc := T.chart.continuousAt_symm ht
    exact hc.fst.snd.prodMk hc.snd
  · apply (contMDiffAt_id (I := 𝓡 4) (n := ∞)).congr_of_eventuallyEq
    filter_upwards [(T.tubeOpen i).isOpen_range.mem_nhds (mem_range_self x)] with y hy
    obtain ⟨z,rfl⟩ := hy
    have he : T.chart.symm (T.tubeMap i z) = ((i,z.1),z.2) :=
      T.chart.left_inv (by rw [T.source]; trivial)
    rw [comp_apply,he]
    rfl

theorem localDiffeo (h : IsSmoothEmbedding (Model 2 1) (𝓡 4) ∞ (T.tubeMap i)) :
    IsLocalDiffeomorph (Model 2 1) (𝓡 4) ∞ (T.tubeMap i) := by
  let : Nonempty Tube := ⟨pole 2,0⟩
  let e := (T.tubeOpen i).toOpenPartialHomeomorph (T.tubeMap i)
  have hi : ContMDiffOn (𝓡 4) (Model 2 1) ∞ e.symm e.target := by
    rw [show e.target = range (T.tubeMap i) from (T.tubeOpen i).toOpenPartialHomeomorph_target _]
    apply (T.smoothInv i h).congr
    rintro _ ⟨z,rfl⟩
    have he : T.chart.symm (T.tubeMap i z) = ((i,z.1),z.2) :=
      T.chart.left_inv (by rw [T.source]; trivial)
    rw [he]
    exact e.left_inv (mem_univ z)
  let g : PartialDiffeomorph (Model 2 1) (𝓡 4) Tube (Sphere 4) ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,h.contMDiff.contMDiffOn,hi⟩
  exact fun x => PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ g (mem_univ x)

end ProductTube

end TwoLink.External
