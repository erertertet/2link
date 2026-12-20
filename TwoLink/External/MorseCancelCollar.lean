module

public import TwoLink.External.MorseCancelAxis

/-!
# Passages respecting the normal coordinates of the two stages
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace
namespace Stage

variable {k l : ℕ} (T : Stage f k l) {y : X}

def TopShift (L : EndShift 3 f (f T.x+T.d)) : Prop :=
  ∀ z ∈ T.box, f z = f T.x+T.d → L.lift.go =ᶠ[𝓝 (z,(0:ℝ))]
    T.chart.symm ∘ Axis.positive ∘ T.frame

def BottomShift (R : EndShift 3 f (f T.x-T.d)) : Prop :=
  ∀ z ∈ T.box, f z = f T.x-T.d → R.lift.go =ᶠ[𝓝 (z,(0:ℝ))]
    T.chart.symm ∘ Axis.negative ∘ T.frame

omit [IsManifold (𝓡 3) ∞ X] in
lemma top_mem (hy : y ∈ T.chart.source) (he : f y = f T.x+T.d) :
    T.chart y ∈ Axis.top k l := by
  intro hz
  have hh := T.chart_height hy
  rw [height,he,show (T.chart y).2 = 0 from hz,norm_zero] at hh
  linarith [T.positive,sq_nonneg ‖(T.chart y).1‖]

omit [IsManifold (𝓡 3) ∞ X] in
lemma bottom_mem (hy : y ∈ T.chart.source) (he : f y = f T.x-T.d) :
    T.chart y ∈ Axis.bottom k l := by
  intro hz
  have hh := T.chart_height hy
  rw [height,he,show (T.chart y).1 = 0 from hz,norm_zero] at hh
  linarith [T.positive,sq_nonneg ‖(T.chart y).2‖]

theorem top_shift [T2Space X] [SecondCountableTopology X]
    (hk : IsCompact (f ⁻¹' {f T.x+T.d})) : ∃ L, T.TopShift L := by
  have hm := T.box_compact.inter_right ((isClosed_singleton (x := f T.x+T.d)).preimage
    T.B.smooth.continuous)
  obtain ⟨L,hL⟩ := T.prescribe T.B hk hm (Axis.top_open k l)
    (fun _ h => ⟨T.box_source h.1,T.top_mem (T.box_source h.1) h.2⟩)
    Axis.positive Axis.positive_zero Axis.positive_near
  exact ⟨L,fun _ h h' => hL _ ⟨h,h'⟩⟩

theorem bottom_shift [T2Space X] [SecondCountableTopology X]
    (hk : IsCompact (f ⁻¹' {f T.x-T.d})) : ∃ R, T.BottomShift R := by
  have hm := T.box_compact.inter_right ((isClosed_singleton (x := f T.x-T.d)).preimage
    T.A.smooth.continuous)
  obtain ⟨L,hL⟩ := T.prescribe T.A hk hm (Axis.bottom_open k l)
    (fun _ h => ⟨T.box_source h.1,T.bottom_mem (T.box_source h.1) h.2⟩)
    Axis.negative Axis.negative_zero Axis.negative_near
  exact ⟨L,fun _ h h' => hL _ ⟨h,h'⟩⟩

variable {A : Level 2 f a} {B : Level 2 f b}
  {L : EndShift 3 f (f T.x+T.d)} {R : EndShift 3 f (f T.x-T.d)}

lemma start_chart {Q : EndShift 3 f b} (P : Passage T.B B L Q) (h : T.TopShift L)
    {u : T.B.Space} (hu : T.B.incl u ∈ T.box) :
    ∀ᶠ q in 𝓝 (u,f T.x+T.d), P.go q ∈ T.chart.source ∧
      T.chart (P.go q) = Axis.positive (T.chart (T.B.incl q.1),q.2-(f T.x+T.d)) := by
  have hs := T.box_source hu
  let m (q : T.B.Space × ℝ) := (T.B.incl q.1,q.2-(f T.x+T.d))
  have hm : Continuous m :=
    (T.B.continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const)
  have ht := hm.tendsto (u,f T.x+T.d)
  have h₀ : m (u,f T.x+T.d) = (T.B.incl u,0) := Prod.ext rfl (sub_self _)
  rw [h₀] at ht
  have hc := (T.frame_smooth (q := (T.B.incl u,0)) hs).continuousAt
  have hp := (Axis.positive_near _ (T.top_mem hs (T.B.height u))).self_of_nhds.1.continuousAt
  have hn : Axis.positive (T.chart (T.B.incl u),0) ∈ T.chart.target := by
    rw [Axis.positive_zero _ (T.top_mem hs (T.B.height _))]
    exact T.chart.map_source hs
  filter_upwards [P.start u,ht.eventually (h _ hu (T.B.height _)),
    ht.eventually (hc.eventually (hp.eventually (T.chart.open_target.eventually_mem hn)))]
    with q hq he hm'
  have he' : P.go q = T.chart.symm (Axis.positive (T.frame (m q))) := hq.trans he
  rw [he']
  exact ⟨T.chart.map_target hm',T.chart.right_inv hm'⟩

lemma finish_chart {Q : EndShift 3 f a} (P : Passage A T.A Q R) (h : T.BottomShift R)
    {u : A.Space} (hu : T.A.incl (P.e u) ∈ T.box) :
    ∀ᶠ q in 𝓝 (u,f T.x-T.d), P.go q ∈ T.chart.source ∧
      T.chart (P.go q) = Axis.negative (T.chart (T.A.incl (P.e q.1)),q.2-(f T.x-T.d)) := by
  have hs := T.box_source hu
  let m (q : A.Space × ℝ) := (T.A.incl (P.e q.1),q.2-(f T.x-T.d))
  have hm : Continuous m :=
    (T.A.continuous.comp (P.e.continuous.comp continuous_fst)).prodMk
      (continuous_snd.sub continuous_const)
  have ht := hm.tendsto (u,f T.x-T.d)
  have h₀ : m (u,f T.x-T.d) = (T.A.incl (P.e u),0) := Prod.ext rfl (sub_self _)
  rw [h₀] at ht
  have hc := (T.frame_smooth (q := (T.A.incl (P.e u),0)) hs).continuousAt
  have hp := (Axis.negative_near _ (T.bottom_mem hs (T.A.height _))).self_of_nhds.1.continuousAt
  have hn : Axis.negative (T.chart (T.A.incl (P.e u)),0) ∈ T.chart.target := by
    rw [Axis.negative_zero _ (T.bottom_mem hs (T.A.height _))]
    exact T.chart.map_source hs
  filter_upwards [P.finish u,ht.eventually (h _ hu (T.A.height _)),
    ht.eventually (hc.eventually (hp.eventually (T.chart.open_target.eventually_mem hn)))]
    with q hq he hm'
  have he' : P.go q = T.chart.symm (Axis.negative (T.frame (m q))) := hq.trans he
  rw [he']
  exact ⟨T.chart.map_target hm',T.chart.right_inv hm'⟩

end Stage
end TwoLink.External.Morse
