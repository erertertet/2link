module

public import TwoLink.External.MorseHandleBlock
public import TwoLink.External.MorseFlowRelative

/-!
# Cutting the standard handle out of a critical band

The larger compact block is contained in the target of the normal chart.
It rules out additional boundary points coming from the edge of the chart.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Normal

open scoped ContDiff Topology Manifold
open Set Filter Manifold Hyperbola

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {x y : X} {d : ℝ} (N : Normal n f x)

def Fits (d : ℝ) : Prop := 0 < d ∧ block N.index (n-N.index) d ⊆ N.e.target

theorem small_fits {r : ℝ} (hr : 0 < r) : ∃ d : ℝ, d < r ∧ N.Fits d := by
  obtain ⟨d,hd,hd',hs⟩ := small_block (N.e.open_target.mem_nhds N.target_zero) hr
  exact ⟨d,hd',hd,hs⟩

def exterior (d : ℝ) : Set X := {y | y ∈ N.e.source → d^2 ≤ width (N.e y)}

lemma exterior_iff (hy : y ∈ N.e.source) : y ∈ N.exterior d ↔ d^2 ≤ width (N.e y) :=
  ⟨fun h => h hy,fun h _ => h⟩

lemma outside_iff : y ∉ N.exterior d ↔ y ∈ N.e.source ∧ width (N.e y) < d^2 := by
  simp [exterior]

lemma exterior_closed (d : ℝ) : IsClosed (N.exterior d) := by
  have he : (N.exterior d)ᶜ = N.e.source ∩ N.e ⁻¹' (width ⁻¹' Iio (d^2)) :=
    Set.ext fun _ => N.outside_iff
  rw [← isOpen_compl_iff,he]
  exact N.e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage N.e.open_source
    (isOpen_Iio.preimage width_smooth.continuous)

lemma excludes_center (hd : 0 < d) : x ∉ N.exterior d := by
  rw [N.outside_iff]
  refine ⟨N.mem,?_⟩
  simp [N.zero,width,sq_pos_of_pos hd]

lemma chart_height (hy : y ∈ N.e.source) : height (N.e y) = f y - f x := by
  rw [N.formula y hy,height]
  ring

lemma inv_height {z : ModelSpace n N.index} (hz : z ∈ N.e.target) :
    f (N.e.symm z) = f x + height z := by
  rw [N.inv_formula hz,height]
  ring

lemma frontier_of_width (hd : 0 < d) (hy : y ∈ N.e.source) (hw : width (N.e y) = d^2) :
    y ∈ frontier (N.exterior d) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ((N.exterior_iff hy).mpr hw.ge),?_⟩
  have ht := N.e.map_source hy
  have hh : Tendsto (fun t : ℝ => N.e.symm (t • N.e y)) (𝓝[<] 1) (𝓝 y) := by
    have hc := (N.e.symm.contMDiffOn_toFun.continuousOn.continuousAt
      (N.e.open_target.mem_nhds ht)).tendsto
    erw [N.e.left_inv hy] at hc
    exact hc.comp (radial_tendsto _)
  apply mem_closure_of_tendsto hh
  filter_upwards [(radial_tendsto _).eventually (N.e.open_target.eventually_mem ht),
    narrower (show 0 < width (N.e y) from hw.symm ▸ sq_pos_of_pos hd)] with t ht' hw'
  apply N.outside_iff.mpr
  refine ⟨N.e.map_target ht',?_⟩
  erw [N.e.right_inv ht']
  exact hw'.trans_eq hw

lemma width_of_frontier (hy : y ∈ frontier (N.exterior d)) (hs : y ∈ N.e.source) :
    width (N.e y) = d^2 := by
  apply le_antisymm _ ((N.exterior_closed d).frontier_subset hy hs)
  by_contra! hn
  apply hy.2
  apply mem_interior_iff_mem_nhds.mpr
  have hh := width_smooth.continuous.continuousAt.comp
    (N.e.contMDiffOn_toFun.continuousOn.continuousAt (N.e.open_source.mem_nhds hs))
  filter_upwards [hh.eventually (isOpen_Ioi.eventually_mem hn)] with z hz
  exact fun _ => le_of_lt hz

lemma wall_source [T2Space X] (hf : Continuous f) (hd : N.Fits d)
    (hy : y ∈ band f (frontier (N.exterior d)) (f x-d) (f x+d)) :
    y ∈ N.e.source := by
  let B := block N.index (n-N.index) d
  let C := N.e.symm '' B
  have hc : IsClosed C :=
    ((block_compact _ _ hd.1).image_of_continuousOn
      (N.e.symm.contMDiffOn_toFun.continuousOn.mono hd.2)).isClosed
  have hm : y ∈ C := by
    by_contra h
    have h₁ : y ∈ closure (N.exterior d)ᶜ := by
      have h' := hy.1
      rw [frontier_eq_closure_inter_closure] at h'
      exact h'.2
    have h₂ : f y ∈ Ioo (f x-2*d) (f x+2*d) :=
      ⟨by linarith [hy.2.1,hd.1],by linarith [hy.2.2,hd.1]⟩
    obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff_nhds.mp h₁ _
      (inter_mem (hc.isOpen_compl.mem_nhds h) ((isOpen_Ioo.preimage hf).mem_nhds h₂))
    obtain ⟨hs,hw⟩ := N.outside_iff.mp hz''
    apply hz
    refine ⟨N.e z,⟨?_,hw.le⟩,N.e.left_inv hs⟩
    rw [N.chart_height hs,abs_le]
    constructor <;> linarith [hz'.1,hz'.2]
  obtain ⟨z,hz,rfl⟩ := hm
  exact N.e.map_target (hd.2 hz)

end TwoLink.External.Morse.Normal
