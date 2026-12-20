module

public import TwoLink.External.CurveWrap

/-!
# Stability of transverse intersections in a smooth family

Local inverse functions give at most one nearby crossing over each
original one. Compactness rules out extra crossings elsewhere. At
interior parameters the local inverse also supplies a crossing.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T : Tube X} {A : ℝ × ℝ → X} {I : Set ℝ} {t : ℝ}

def hits (T : Tube X) (I : Set ℝ) (f : ℝ → X) := I ∩ f ⁻¹' T.trace

def Simple (T : Tube X) (I : Set ℝ) (f : ℝ → X) :=
  ∀ t ∈ T.hits I f, deriv (T.scalar ∘ f) t ≠ 0

def leaf (A : ℝ × ℝ → X) (s : ℝ) (u : ℝ) := A (s,u)

lemma uniform_leaf {P : ℝ × ℝ → Prop} (hi : IsCompact I)
    (h : ∀ t ∈ I, ∀ᶠ z in 𝓝 ((0:ℝ),t), P z) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ I, P (s,t) :=
  uniform_fibre (P := fun z => P z.swap) hi (fun _ ht => (continuous_snd.prodMk continuous_fst).continuousAt.eventually (h _ ht))

lemma hit_graph (hT : T.Smooth)
    (hs : ∀ᶠ z in 𝓝 ((0:ℝ),t), ContMDiffAt plane (𝓡 2) ∞ A z)
    (ht : A (0,t) ∈ T.trace) (hd : deriv (T.scalar ∘ leaf A 0) t ≠ 0) :
    IsLocalDiffeomorphAt plane plane ∞ (graph (T.scalar ∘ A)) (0,t) := by
  refine graph_local ?_ hd
  filter_upwards [hs,hs.self_of_nhds.continuousAt.eventually
    (T.emb.isOpen_range.mem_nhds (T.trace_subset ht))] with z hz hx
  exact contMDiffAt_iff_contDiffAt.mp ((hT.scalar hx).comp z hz)

theorem perturb_upper [T2Space X] (hT : T.Smooth) (hi : IsCompact I)
    (hs : ∀ t ∈ I, ∀ᶠ z in 𝓝 ((0:ℝ),t), ContMDiffAt plane (𝓡 2) ∞ A z)
    (hf : (T.hits I (leaf A 0)).Finite) (hd : T.Simple I (leaf A 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), (T.hits I (leaf A s)).Finite ∧ T.Simple I (leaf A s) ∧
      (T.hits I (leaf A s)).ncard ≤ (T.hits I (leaf A 0)).ncard := by
  let H := T.hits I (leaf A 0)
  let G := graph (T.scalar ∘ A)
  have ho : ∀ t ∈ H, ∃ V ∈ 𝓝 ((0:ℝ),t), InjOn G V := fun t ht =>
    local_inj (hit_graph hT (hs t ht.1) ht.2 (hd t ht))
  choose! V hv hu using ho
  let P (z : ℝ × ℝ) := A z ∈ T.trace →
    (∃ t ∈ H, z ∈ V t) ∧ deriv (T.scalar ∘ leaf A z.1) z.2 ≠ 0
  have hh : ∀ t ∈ I, ∀ᶠ z in 𝓝 ((0:ℝ),t), P z := by
    intro t ht
    by_cases hp : A (0,t) ∈ T.trace
    · have ht' : t ∈ H := ⟨ht,hp⟩
      have hg := hit_graph hT (hs t ht) hp (hd t ht')
      filter_upwards [hv t ht',local_near hg,hs t ht] with z hz hg' hs' h
      have hc := contMDiffAt_iff_contDiffAt.mp ((hT.scalar (T.trace_subset h)).comp z hs')
      exact ⟨⟨t,ht',hz⟩,(graph_bijective (hc.differentiableAt (by simp))).mp
        (hg'.mfderivToContinuousLinearEquiv (by simp)).bijective⟩
    · filter_upwards [(hs t ht).self_of_nhds.continuousAt.eventually
        (T.open_compl.mem_nhds hp)] with z hz h
      exact False.elim (hz h)
  filter_upwards [uniform_leaf hi hh] with s hs'
  let K := T.hits I (leaf A s)
  have hK : ∀ t ∈ K, ∃ u ∈ H, (s,t) ∈ V u := fun t ht => (hs' t ht.1 ht.2).1
  choose! q hq hV using hK
  have hm : MapsTo q K H := fun t ht => hq t ht
  have hj : InjOn q K := by
    intro t ht u hu' he
    have hu'' : (s,u) ∈ V (q t) := he.symm ▸ hV u hu'
    have he' : G (s,t) = G (s,u) :=
      Prod.ext ((T.scalar_core ht.2).trans (T.scalar_core hu'.2).symm) rfl
    exact congrArg Prod.snd (hu _ (hq _ ht) (hV _ ht) hu'' he')
  exact ⟨hf.of_injOn hm hj,fun t ht => (hs' t ht.1 ht.2).2,
    ncard_le_ncard_of_injOn q hq hj hf⟩

theorem perturb_hit (hT : T.Smooth)
    (hs : ∀ᶠ z in 𝓝 ((0:ℝ),t), ContMDiffAt plane (𝓡 2) ∞ A z)
    (ht : A (0,t) ∈ T.trace) (hd : deriv (T.scalar ∘ leaf A 0) t ≠ 0)
    (hi : I ∈ 𝓝 t) :
    ∀ᶠ s in 𝓝 (0:ℝ), (T.hits I (leaf A s)).Nonempty := by
  have hg := hit_graph hT hs ht hd
  let G := graph (T.scalar ∘ A)
  let v := hg.localInverse
  have h := change_of_local hg
  have h₀ : G (0,t) = (0,0) := Prod.ext (T.scalar_core ht) rfl
  have hl : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 (G (0,t))) := by
    rw [h₀];exact (continuous_const.prodMk continuous_id).continuousAt
  have hv : Tendsto (fun s : ℝ => v (0,s)) (𝓝 0) (𝓝 ((0:ℝ),t)) := h.symm.tends.comp hl
  filter_upwards [hl.eventually h.right,hv.eventually (continuousAt_snd.eventually hi),
    hv.eventually (hs.self_of_nhds.continuousAt.eventually (T.emb.isOpen_range.mem_nhds
      (T.trace_subset ht)))] with s he h₁ h₂
  have h₃ : (v (0,s)).1 = s := congrArg Prod.snd he
  refine ⟨(v (0,s)).2,h₁,?_⟩
  change A (s,(v (0,s)).2) ∈ T.trace
  rw [show (s,(v (0,s)).2) = v (0,s) from Prod.ext h₃.symm rfl]
  exact (T.scalar_zero h₂).mp (congrArg Prod.fst he)

end TwoLink.External.Curve.Tube
