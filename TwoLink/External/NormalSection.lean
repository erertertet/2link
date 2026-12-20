module

public import TwoLink.External.NormalShift
public import TwoLink.External.SardFiber
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local normal translations from sections

A local section over the origin proves surjectivity of the coordinate
derivative. The product chart of this submersion supplies translations.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.NormalShift

open Set Filter Function Manifold Topology
open scoped Topology Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {g : X → E 2} {x : X}

structure Regular (g : X → E 2) (x : X) : Prop where
  smooth : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 5) (𝓡 2) ∞ g y
  section_at : ∃ h : E 2 → X, h 0 = x ∧ ContMDiffAt (𝓡 2) (𝓡 5) ∞ h 0 ∧
    ∀ᶠ v in 𝓝 (0:E 2), g (h v) = v

lemma Regular.zero (h : Regular g x) : g x = 0 := by
  obtain ⟨s,e,_,hs⟩ := h.section_at
  rw [← e]
  exact hs.self_of_nhds

theorem of_chart (c : OpenPartialHomeomorph X (E 2 × E 3)) (hx : x ∈ c.source)
    (he : ∀ y ∈ c.source, (c y).1 = g y)
    (hd : ContMDiffOn (𝓡 5) 𝓘(ℝ,E 2 × E 3) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,E 2 × E 3) (𝓡 5) ∞ c.symm c.target) : Local g x := by
  let w (q : X × E 2) := c q.1 + (q.2,(0:E 3))
  have h₀ (y : X) : w (y,0) = c y := by simp [w]
  have hs (q : X × E 2) (hq : q.1 ∈ c.source) :
      ContMDiffAt model 𝓘(ℝ,E 2 × E 3) ∞ w q :=
    ((hd.contMDiffAt (c.open_source.mem_nhds hq)).comp q contMDiffAt_fst).add
      (contMDiffAt_snd.prodMk_space contMDiffAt_const)
  have ht : ∀ᶠ q in 𝓝 (x,(0:E 2)), q.1 ∈ c.source ∧ w q ∈ c.target :=
    ((c.open_source.preimage continuous_fst).eventually_mem hx).and
      ((hs _ hx).continuousAt.eventually
        (c.open_target.eventually_mem (by rw [h₀]; exact c.map_source hx)))
  refine ⟨c.symm ∘ w,?_,?_,?_⟩
  · filter_upwards [c.open_source.mem_nhds hx] with y hy
    rw [comp_apply,h₀,c.left_inv hy]
  · exact ht.mono fun q hq => (hi.contMDiffAt (c.open_target.mem_nhds hq.2)).comp q (hs q hq.1)
  filter_upwards [ht] with q hq
  rw [comp_apply,← he _ (c.map_target hq.2),c.right_inv hq.2]
  exact congrArg (· + q.2) (he _ hq.1)

variable [IsManifold (𝓡 5) ∞ X]

theorem Regular.translate (h : Regular g x) : Local g x := by
  let c := chartAt (E 5) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  have hd : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (g ∘ c.symm) y := by
    filter_upwards [ht.eventually h.smooth,c.open_target.mem_nhds (c.map_source hx)] with y hy hy'
    exact contMDiffAt_iff_contDiffAt.mp
      (hy.comp y (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy')))
  obtain ⟨s,he,hs,hu⟩ := h.section_at
  have hcs : ContMDiffAt (𝓡 5) (𝓡 5) ∞ c (s 0) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (by rwa [he]))
  have hc : DifferentiableAt ℝ (c ∘ s) 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hcs.comp _ hs)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (g ∘ c.symm) ((c ∘ s) 0) := by
    rw [comp_apply,he]
    exact hd.self_of_nhds.differentiableAt (by simp)
  have h₁ : (g ∘ c.symm) ∘ (c ∘ s) =ᶠ[𝓝 (0:E 2)] id := by
    filter_upwards [hu,hs.continuousAt.eventually
      (c.open_source.eventually_mem (by rwa [he]))] with v hv hv'
    simp only [comp_apply,c.left_inv hv',hv,id_eq]
  have h₂ := (hf.hasFDerivAt.comp _ hc.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq h₁)
  have ha : Surjective (fderiv ℝ (g ∘ c.symm) (c x)) := by
    rw [show c x = (c ∘ s) 0 by rw [comp_apply,he]]
    exact fun v => ⟨_,DFunLike.congr_fun h₂ v⟩
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hd
  obtain ⟨e,he,hx',_,hc,hi⟩ := Sard.product_chart (D := E 3) ho
    (fun y hy => (hU hy).contDiffWithinAt) hm ha (by simp)
  apply of_chart (c.trans e) ⟨hx,hx'⟩
  · intro y hy
    change (e (c y)).1 = g y
    rw [he,comp_apply,c.left_inv hy.1]
  · intro y hy
    have h : ContDiffAt ℝ ∞ e (c y) := hc.contDiffAt (e.open_source.mem_nhds hy.2)
    exact (h.contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.1))).contMDiffWithinAt
  intro z hz
  exact ((contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.2)).comp z
    (hi.contDiffAt (e.open_target.mem_nhds hz.1)).contMDiffAt).contMDiffWithinAt

theorem regular_uniform [T2Space X] [SecondCountableTopology X] {K : Set X}
    (hk : IsCompact K) (h : ∀ x ∈ K, Regular g x) :
    ∃ G : Motion X, ∀ x ∈ K, Translates g G.go x :=
  uniform hk fun x hx => (h x hx).translate

end TwoLink.External.NormalShift
