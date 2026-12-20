module

public import TwoLink.External.MorseFlowShift
public import TwoLink.External.RegularLocalTube
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Inverting a smooth shift with time retained

The graph map sends (x,t) to (F(x,t),t). At time zero its restriction
to the horizontal space is the identity, and its last coordinate is
unchanged. The inverse function theorem applies in product coordinates.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Shift

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  (F : Shift n X)

def graph (q : X × ℝ) := (F.go q,q.2)

lemma graph_zero (x : X) : F.graph (x,0) = (x,0) := by simp [graph,F.center]

lemma graph_smooth (x : X) :
    ∀ᶠ q in 𝓝 (x,(0:ℝ)), ContMDiffAt (timeModel n) (timeModel n) ∞ F.graph q :=
  (F.smooth x).mono fun _ h => h.prodMk contMDiffAt_snd

lemma graph_tendsto (x : X) : Tendsto F.graph (𝓝 (x,0)) (𝓝 (x,0)) := by
  simpa only [F.graph_zero] using (F.graph_smooth x).self_of_nhds.continuousAt.tendsto

abbrev coordinates (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X] (x : X) :=
  (chart n x).prod (OpenPartialHomeomorph.refl ℝ)

def expr (x : X) := coordinates n x ∘ F.graph ∘ (coordinates n x).symm

lemma expr_zero (x : X) {z : E n} (hz : z ∈ (chart n x).target) :
    F.expr x (z,0) = (z,0) := by
  change (chart n x (F.go ((chart n x).symm z,0)),(0:ℝ)) = _
  rw [F.center,(chart n x).right_inv hz]

variable [IsManifold (𝓡 n) ∞ X]

lemma coordinates_smooth (x : X) :
    ContMDiffOn (timeModel n) 𝓘(ℝ,E n × ℝ) ∞ (coordinates n x) (coordinates n x).source := by
  intro z hz
  have hd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chart n x) z.1 :=
    contMDiffOn_chart.contMDiffAt ((chart n x).open_source.mem_nhds hz.1)
  exact ((hd.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd).contMDiffWithinAt

lemma coordinates_smooth_symm (x : X) :
    ContMDiffOn 𝓘(ℝ,E n × ℝ) (timeModel n) ∞ (coordinates n x).symm (coordinates n x).target := by
  intro z hz
  have hd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chart n x).symm z.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chart n x).open_target.mem_nhds hz.1)
  exact ((hd.comp z contDiffAt_fst.contMDiffAt).prodMk
    contDiffAt_snd.contMDiffAt).contMDiffWithinAt

lemma expr_smooth (x : X) :
    ∀ᶠ q in 𝓝 (chart n x x,(0:ℝ)), ContDiffAt ℝ ∞ (F.expr x) q := by
  let c := coordinates n x
  have hx : (x,(0:ℝ)) ∈ c.source := ⟨mem_chart_source _ _,mem_univ _⟩
  have ht : Tendsto c.symm (𝓝 (c (x,0))) (𝓝 (x,0)) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  change ∀ᶠ q in 𝓝 (c (x,0)), _
  filter_upwards [ht.eventually (F.graph_smooth x),
    c.open_target.eventually_mem (c.map_source hx),
    ((F.graph_tendsto x).comp ht).eventually (c.open_source.eventually_mem hx)] with q hq ht' hs
  exact contMDiffAt_iff_contDiffAt.mp
    (((coordinates_smooth x).contMDiffAt (c.open_source.mem_nhds hs)).comp q
      (hq.comp q ((coordinates_smooth_symm x).contMDiffAt (c.open_target.mem_nhds ht'))))

lemma expr_invertible (x : X) : (fderiv ℝ (F.expr x) (chart n x x,0)).IsInvertible := by
  have hx := (chart n x).map_source (mem_chart_source _ _)
  have h₁ : ∀ᶠ y in 𝓝 (chart n x x), (F.expr x (y,0)).1 = y := by
    filter_upwards [(chart n x).open_target.eventually_mem hx] with y hy
    rw [F.expr_zero x hy]
  have hi := RegularLevel.injective_derivative (f := F.expr x)
    ((F.expr_smooth x).self_of_nhds.differentiableAt (by simp))
    differentiableAt_fst differentiableAt_snd h₁ (Eventually.of_forall fun _ => rfl)
  exact Sard.invertible_of_surjective rfl
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (F.expr x) (chart n x x,0)).toLinearMap) rfl).mp hi)

theorem graph_local (x : X) :
    IsLocalDiffeomorphAt (timeModel n) (timeModel n) ∞ F.graph (x,0) := by
  let c := coordinates n x
  have hx : (x,(0:ℝ)) ∈ c.source := ⟨mem_chart_source _ _,mem_univ _⟩
  let d : PartialDiffeomorph (timeModel n) 𝓘(ℝ,E n × ℝ) (X × ℝ) (E n × ℝ) ∞ :=
    ⟨c.toPartialEquiv,c.open_source,c.open_target,coordinates_smooth x,coordinates_smooth_symm x⟩
  have ht : Tendsto c.symm (𝓝 (c (x,0))) (𝓝 (x,0)) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  obtain ⟨V,hV,hv,hm⟩ := _root_.mem_nhds_iff.mp
    ((F.expr_smooth x).and (((F.graph_tendsto x).comp ht).eventually (c.open_source.eventually_mem hx)))
  have hs : ContDiffOn ℝ ∞ (F.expr x) V := fun _ hz => (hV hz).1.contDiffWithinAt
  obtain ⟨e,he,hm',hu,hi⟩ := Sard.inverse_chart hv hs hm (F.expr_invertible x)
  have hf : ContDiffOn ℝ ∞ e e.source := by rw [he]; exact hs.mono hu
  let b : PartialDiffeomorph 𝓘(ℝ,E n × ℝ) 𝓘(ℝ,E n × ℝ) (E n × ℝ) (E n × ℝ) ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      contMDiffOn_iff_contDiffOn.mpr hf,contMDiffOn_iff_contDiffOn.mpr hi⟩
  have h' : e (c (x,0)) ∈ c.target := by
    change e (chart n x x,0) ∈ c.target
    rw [he,F.expr_zero x ((chart n x).map_source (mem_chart_source _ _))]
    exact c.map_source hx
  unfold IsLocalDiffeomorphAt
  refine ⟨(d.trans b).trans d.symm,⟨⟨hx,hm'⟩,h'⟩,?_⟩
  intro z hz
  change F.graph z = c.symm (e (c z))
  have hz' : F.graph (c.symm (c z)) ∈ c.source := (hV (hu hz.1.2)).2
  rw [he]
  change F.graph z = c.symm (c (F.graph (c.symm (c z))))
  rw [c.left_inv hz',c.left_inv hz.1.1]

end TwoLink.External.Morse.Shift
