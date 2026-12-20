module

public import TwoLink.External.MorseCancelPanel
public import TwoLink.External.MorseCancelChart

/-!
# Regularity of a formula in a normal chart
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  {f : X → ℝ} {a b : ℝ}
  {c d u v : ℝ} {x : X}

open Hyperbola
namespace Cancellation

def AxisSlope {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : Y → ℝ) (z : Y) : Prop :=
  ∃ p : ℝ → Y, p 0 = z ∧ ContDiffAt ℝ ∞ p 0 ∧ ∃ r ≠ 0, HasDerivAt (g ∘ p) r 0

end Cancellation

open Cancellation
namespace Stage

open scoped Classical

variable {k l : ℕ} (T : Stage f k l) (m : E k × E l → ℝ)

def alter (y : X) := if y ∈ T.chart.source then m (T.chart y) else f y

lemma alter_eq (hx : x ∈ T.chart.source) : T.alter m =ᶠ[𝓝 x] m ∘ T.chart :=
  (T.chart.open_source.eventually_mem hx).mono fun _ h => ite_eq_left h

lemma alter_smooth (hx : x ∈ T.chart.source) (hs : ContDiffAt ℝ ∞ m (T.chart x)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (T.alter m) x :=
  (hs.contMDiffAt.comp x (T.chart_smooth hx)).congr_of_eventuallyEq (T.alter_eq m hx)

lemma alter_slope (hx : x ∈ T.chart.source) (hs : AxisSlope m (T.chart x)) :
    Slope 3 (T.alter m) x := by
  obtain ⟨p,hp,hs,t,ht,hd⟩ := hs
  have he : p 0 ∈ T.chart.target := hp.symm ▸ T.chart.map_source hx
  refine ⟨T.chart.symm ∘ p,by rw [comp_apply,hp]; exact T.chart.left_inv hx,
    (T.inv_smooth he).comp 0 hs.contMDiffAt,t,ht,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.continuousAt.eventually (T.chart.open_target.eventually_mem he)] with z hz
  simp only [comp_apply,alter]
  erw [ite_eq_left (T.chart.map_target hz),T.chart.right_inv hz]

lemma alter_off [T2Space X] (hx : x ∉ T.box) (hh : |f x - f T.x| ≤ T.d)
    (he : ∀ z, |height z| ≤ 2*T.d → T.d^2 < width z → m z = f T.x+height z) :
    T.alter m =ᶠ[𝓝 x] f := by
  have hp : |f x-f T.x| < 2*T.d := by linarith [T.positive]
  have hc : Continuous (fun z => |f z-f T.x|) :=
    (T.A.smooth.continuous.sub continuous_const).abs
  filter_upwards [T.box_compact.isClosed.isOpen_compl.mem_nhds hx,
    hc.continuousAt.eventually (gt_mem_nhds hp)] with y hy ht
  unfold alter
  split
  · next h =>
      have hb : T.d^2 < width (T.chart y) := lt_of_not_ge fun h' =>
        hy (T.in_box h (le_of_lt ht) h')
      rw [he _ (by rw [T.chart_height h]; exact le_of_lt ht) hb,T.chart_height h,add_sub_cancel]
  rfl

lemma box_center : T.x ∈ T.box := by
  apply T.in_box T.chart_mem
  · simp only [sub_self,abs_zero]
    linarith [T.positive]
  simp [T.chart_zero,width,sq_nonneg]

theorem panel [T2Space X] [IsManifold (𝓡 3) ∞ X]
    (hu : u ≤ f T.x-T.d) (hv : f T.x+T.d ≤ v)
    (hr : ∀ y, f y ∈ Icc (f T.x-T.d) (f T.x+T.d) → Critical 3 f y → y = T.x)
    (he : ∀ z, |height z| ≤ 2*T.d → T.d^2 < width z → m z = f T.x+height z)
    (hs : ∀ z ∈ block k l T.d, |height z| ≤ T.d →
      ContDiffAt ℝ ∞ m z ∧ AxisSlope m z ∧ m z ∈ Icc u v) :
    ∃ P : Panel f (f T.x-T.d) (f T.x+T.d) u v, P.g = T.alter m := by
  have h (y : X) (hy : f y ∈ Icc (f T.x-T.d) (f T.x+T.d)) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (T.alter m) y ∧
      Slope 3 (T.alter m) y ∧ T.alter m y ∈ Icc u v := by
    have hh : |f y-f T.x| ≤ T.d := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
    by_cases hm : y ∈ T.box
    · have ha := T.box_source hm
      have hz : T.chart y ∈ block k l T.d := by
        obtain ⟨z,hz,rfl⟩ := hm
        erw [T.chart.right_inv (T.fits hz)]
        exact hz
      rw [← T.chart_height ha] at hh
      obtain ⟨h₁,h₂,h₃⟩ := hs _ hz hh
      exact ⟨T.alter_smooth _ ha h₁,T.alter_slope _ ha h₂,
        by rw [alter,ite_eq_left ha]; exact h₃⟩
    have he' := T.alter_off m hm hh he
    have hn : ¬ Critical 3 f y := fun hc => hm ((hr _ hy hc).symm ▸ T.box_center)
    exact ⟨(T.A.smooth y).congr_of_eventuallyEq he',
      (Slope.of_regular T.A.smooth hn).congr he',
      by rw [he'.self_of_nhds]; exact ⟨hu.trans hy.1,hy.2.trans hv⟩⟩
  exact ⟨⟨T.alter m,fun _ hy => (h _ hy).1,fun _ hy => (h _ hy).2.1,fun _ hy => (h _ hy).2.2⟩,
    rfl⟩

end Stage
end TwoLink.External.Morse
