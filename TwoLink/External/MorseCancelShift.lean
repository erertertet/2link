module

public import TwoLink.External.MorseCancelChart

/-!
# Prescription of end shifts in Morse coordinates

The local model can be prescribed on any compact subset of a regular
level. In particular it can be fixed near an entire attaching sphere.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

theorem EndShift.prescribe [T2Space X] [SecondCountableTopology X]
    (A : Level 2 f a) (hk : IsCompact (f ⁻¹' {a}))
    {K U : Set X} (hK : IsCompact K) (ho : IsOpen U) (hi : K ⊆ U)
    (F : LocalShift 3 f U) :
    ∃ L : EndShift 3 f a, ∀ y ∈ K, L.lift.go =ᶠ[𝓝 (y,(0:ℝ))] F.go := by
  obtain ⟨G,hG,he⟩ := F.extend ho hK.isClosed hi
  obtain ⟨D,hD,h⟩ := G.complete A.smooth hk A.regular
  refine ⟨⟨D.exactSet f,D.open_exact f,fun _ hx => hD hx,
    ⟨D.go,fun _ _ => D.center _,fun _ _ => D.smooth _,fun _ hx => hx⟩⟩,?_⟩
  exact fun y hy => (h _ (hG hy)).trans (he y hy)

open Hyperbola

namespace Stage

variable {k l : ℕ} (T : Stage f k l) {y : X}

def frame (T : Stage f k l) (q : X × ℝ) := (T.chart q.1,q.2)

omit [IsManifold (𝓡 3) ∞ X] in
lemma frame_smooth {q : X × ℝ} (hy : q.1 ∈ T.chart.source) :
    ContMDiffAt (timeModel 3) 𝓘(ℝ,(E k × E l) × ℝ) ∞ T.frame q :=
  ((T.chart_smooth hy).comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd

omit [IsManifold (𝓡 3) ∞ X] in
lemma source_open {V : Set (E k × E l)} (hv : IsOpen V) :
    IsOpen (T.chart.source ∩ T.chart ⁻¹' V) :=
  T.chart.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage T.chart.open_source hv

def in_chart {V : Set (E k × E l)}
    (F : (E k × E l) × ℝ → E k × E l)
    (h₀ : ∀ z ∈ V, F (z,0) = z)
    (h : ∀ z ∈ V, ∀ᶠ q in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ F q ∧
      height (F q) = height q.1 + q.2) :
    LocalShift 3 f (T.chart.source ∩ T.chart ⁻¹' V) := by
  have he (z : X) (hz : z ∈ T.chart.source ∩ T.chart ⁻¹' V) :
      ∀ᶠ q in 𝓝 (z,(0:ℝ)), q.1 ∈ T.chart.source ∧
      ContMDiffAt (timeModel 3) 𝓘(ℝ,E k × E l) ∞ (F ∘ T.frame) q ∧
      F (T.frame q) ∈ T.chart.target ∧
      height (F (T.frame q)) = height (T.chart q.1) + q.2 := by
    have ht := (T.frame_smooth (q := (z,0)) hz.1).continuousAt
    have hp : ContinuousAt F (T.frame (z,0)) := (h _ hz.2).self_of_nhds.1.continuousAt
    have hm : F (T.frame (z,0)) ∈ T.chart.target := by
      change F (T.chart z,0) ∈ _
      rw [h₀ _ hz.2]
      exact T.chart.map_source hz.1
    filter_upwards [(T.chart.open_source.preimage continuous_fst).eventually_mem hz.1,
      ht.eventually (h _ hz.2), (hp.comp ht).eventually
        (T.chart.open_target.eventually_mem hm)] with q hq hs hm'
    exact ⟨hq,hs.1.contMDiffAt.comp q (T.frame_smooth hq),hm',hs.2⟩
  refine ⟨T.chart.symm ∘ F ∘ T.frame,?_,?_,?_⟩
  · intro z hz
    change T.chart.symm (F (T.chart z,0)) = z
    rw [h₀ _ hz.2]
    exact T.chart.left_inv hz.1
  · intro z hz
    exact (he _ hz).mono fun q hq => (T.inv_smooth hq.2.2.1).comp q hq.2.1
  intro z hz
  filter_upwards [he z hz] with q hq
  change f (T.chart.symm (F (T.frame q))) = _
  rw [T.inv_height hq.2.2.1,hq.2.2.2,T.chart_height hq.1]
  ring

theorem prescribe [T2Space X] [SecondCountableTopology X]
    (A : Level 2 f a) (hk : IsCompact (f ⁻¹' {a})) {K : Set X}
    (hK : IsCompact K) {V : Set (E k × E l)} (hv : IsOpen V)
    (hi : K ⊆ T.chart.source ∩ T.chart ⁻¹' V)
    (F : (E k × E l) × ℝ → E k × E l)
    (h₀ : ∀ z ∈ V, F (z,0) = z)
    (h : ∀ z ∈ V, ∀ᶠ q in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ F q ∧
      height (F q) = height q.1 + q.2) :
    ∃ L : EndShift 3 f a, ∀ y ∈ K,
      L.lift.go =ᶠ[𝓝 (y,(0:ℝ))] T.chart.symm ∘ F ∘ T.frame :=
  EndShift.prescribe A hk hK (T.source_open hv) hi (T.in_chart F h₀ h)

end Stage
end TwoLink.External.Morse
