module

public import TwoLink.External.EngulfCell
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Arbitrarily small smooth Euclidean cells

A sufficiently small ball in a coordinate chart is the image of a
smooth open embedding defined on all of Euclidean space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Engulf

open Set Metric Manifold
open scoped ContDiff Manifold Topology

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [IsManifold (𝓡 5) ∞ X]

theorem exists_cell_in {U : Set X} {x : X} (hu : U ∈ 𝓝 x) :
    ∃ A : Cell X, A.map 0 = x ∧ range A.map ⊆ U := by
  let c := chartAt (E 5) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have ht := c.map_source hx
  have hn : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (c.open_target.mem_nhds ht) ((c.symm.continuousAt ht).preimage_mem_nhds hn))
  let b := OpenPartialHomeomorph.univBall (c x) r
  let e := b.trans c.symm
  have hb : b.target = ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hm (z : E 5) : b z ∈ ball (c x) r := hb ▸ b.map_source (by simp [b])
  have he (z : E 5) : z ∈ e.source := ⟨by simp [b],(hs (hm z)).1⟩
  have h₁ : ContMDiffOn (𝓡 5) (𝓡 5) ∞ e e.source :=
    contMDiffOn_chart_symm.comp OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun _ h => h.2
  have h₂ : ContMDiffOn (𝓡 5) (𝓡 5) ∞ e.symm e.target := by
    have hi : ContMDiffOn (𝓡 5) (𝓡 5) ∞ b.symm b.target := by
      rw [hb]
      exact contMDiffOn_iff_contDiffOn.mpr OpenPartialHomeomorph.contDiffOn_univBall_symm
    exact hi.comp (contMDiffOn_chart.mono (fun _ h => h.1)) (fun _ h => h.2)
  let d : PartialDiffeomorph (𝓡 5) (𝓡 5) (E 5) X ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,h₁,h₂⟩
  have hl : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ e :=
    fun z => PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ d (he z)
  refine ⟨⟨e,fun z w => e.injOn (he z) (he w),hl⟩,?_,?_⟩
  · change c.symm (b 0) = x
    rw [show b 0 = c x from OpenPartialHomeomorph.univBall_apply_zero _ _,c.left_inv hx]
  · rintro _ ⟨z,rfl⟩
    exact (hs (hm z)).2

theorem exists_cell (x : X) : ∃ A : Cell X, A.map 0 = x := by
  obtain ⟨A,ha,_⟩ := exists_cell_in (x := x) (U := univ) Filter.univ_mem
  exact ⟨A,ha⟩

end TwoLink.External.Engulf
