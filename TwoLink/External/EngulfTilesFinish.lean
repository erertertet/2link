module

public import TwoLink.External.EngulfTilesMesh
public import TwoLink.External.EngulfCompose

/-!
# Reduction of smooth surface engulfing to points, edges, and squares

Cover the compact surface by finitely many cell cores. At the inductive
step shift the mesh generically to keep its dual grid off the entire
surface. The new part now lies in a finite grid of squares. Grow the
previous cell around that grid and pull it back at a small nonzero time.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Function Metric Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X]
  {K : Set X}

namespace Tile

lemma pull_back (hK : IsCompact K) (a A : Cell X) (m : Mesh 2)
    (hd : Disjoint (a.map '' m.bad) K) (hs : a.act m 0 '' K ⊆ range A.map) :
    ∃ C : Cell X, K ⊆ range C.map := by
  let U := (fun q : ℝ × X => a.act m q.1 q.2) ⁻¹' range A.map
  have hm : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have hn : x ∉ a.map '' m.bad := fun hb => disjoint_left.mp hd hb hx
    exact mem_interior_iff_mem_nhds.mpr
      ((a.act_joint m hn).preimage_mem_nhds (A.open_range.mem_nhds
        (hs (mem_image_of_mem _ hx))))
  obtain ⟨V,W,hV,_,hv,hw,hu⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hm
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hV _ (hv (mem_singleton _))
  have ht : r/2 ∈ V := hr' (by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  obtain ⟨D,hD⟩ := a.act_motion m (half_pos hr).ne'
  refine ⟨A.move D.symm,?_⟩
  intro x hx
  have he : a.act m (r/2) x ∈ range A.map :=
    show (r/2,x) ∈ U from interior_subset (hu (show (r/2,x) ∈ V ×ˢ W from ⟨ht,hw hx⟩))
  rw [← hD] at he
  obtain ⟨z,hz⟩ := he
  exact ⟨z,(congrArg D.symm hz).trans (D.symm_apply_apply x)⟩

lemma insert_cell (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (h₂ : AddPlate 2 X)
    (hK : Thin K) (e A : Cell X) (hs : K \ e.core ⊆ range A.map) :
    ∃ C : Cell X, K ⊆ range C.map := by
  obtain ⟨m,h⟩ := e.preserve (hK.compact.isClosed.inter e.core_open.isClosed_compl)
    A.open_range hs
  obtain ⟨p,hp,hdis,_⟩ := transverse e m.thin_bad hK m.diagram one_pos
  have he : (e.center p).map = fun z => e.map (p+z) := funext (e.center_apply p)
  rw [← he] at hdis
  obtain ⟨hA,hq⟩ := h p hp
  have hn (x : X) (hx : x ∈ K) : x ∉ (e.center p).map '' m.bad :=
    fun hb => disjoint_left.mp hdis hb hx
  have ht : Thin ((e.center p).act m 0 '' (K \ e.core)) :=
    (hK.inter_closed e.core_open.isClosed_compl).image
      (fun x hx => (e.center p).act_smooth m (hn x hx.1))
  obtain ⟨C,hC⟩ := grow h₀ h₁ h₂ ht (e.gridCell m p) A hA hq
  apply pull_back hK.compact (e.center p) C m hdis
  rintro _ ⟨x,hx,rfl⟩
  by_cases hu : x ∈ e.core
  · exact hC (Or.inr (e.included m p (e.act_core m hp hu (hn x hx))))
  exact hC (Or.inl (mem_image_of_mem _ ⟨hx,hu⟩))

lemma finite_cover [Nonempty X] [IsManifold (𝓡 5) ∞ X]
    (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (h₂ : AddPlate 2 X)
    (hK : Thin K) {ι : Type} (e : ι → Cell X) (s : Finset ι)
    (hc : K ⊆ ⋃ i ∈ s, (e i).core) : ∃ C : Cell X, K ⊆ range C.map := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty] at hc
    obtain ⟨A,_⟩ := exists_cell (Classical.arbitrary X)
    exact ⟨A,hc.trans (empty_subset _)⟩
  | @insert i s _ ih =>
    have ht : Thin (K \ (e i).core) := hK.inter_closed (e i).core_open.isClosed_compl
    have hs : K \ (e i).core ⊆ ⋃ j ∈ s, (e j).core := by
      intro x hx
      have h := hc hx.1
      rw [Finset.set_biUnion_insert] at h
      exact h.resolve_left hx.2
    obtain ⟨A,hA⟩ := ih ht hs
    exact insert_cell h₀ h₁ h₂ hK (e i) A hA

end Tile

theorem engulfs_of_plates [Nonempty X] [IsManifold (𝓡 5) ∞ X]
    (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (h₂ : AddPlate 2 X) : Engulfs X := by
  intro K hK
  choose e he using (fun x : X => exists_cell x)
  have hc : K ⊆ ⋃ x, (e x).core := fun x _ =>
    mem_iUnion.mpr ⟨x,by have h := (e x).core_mem; rwa [he] at h⟩
  obtain ⟨s,hs⟩ := hK.compact.elim_finite_subcover _ (fun x => (e x).core_open) hc
  exact Tile.finite_cover h₀ h₁ h₂ hK e s hs

end TwoLink.External.Engulf
