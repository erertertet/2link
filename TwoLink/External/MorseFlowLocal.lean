module

public import TwoLink.External.MorseFlowShift
public import TwoLink.External.SardFiber
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local height coordinates and prescribed local shifts

In a regular chart for the height function, change its first coordinate
and hold all other coordinates fixed. A cutoff extends any such local
formula across the whole manifold near time zero.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {U K : Set X} {f : X → ℝ} {x : X}

structure LocalShift (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (U : Set X) where
  go : X × ℝ → X
  center : ∀ x ∈ U, go (x,0) = x
  smooth : ∀ x ∈ U, ∀ᶠ q in 𝓝 (x,(0 : ℝ)), ContMDiffAt (timeModel n) (𝓡 n) ∞ go q
  change : ∀ x ∈ U, ∀ᶠ q in 𝓝 (x,(0:ℝ)), f (go q) = f q.1 + q.2

namespace LocalShift

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem of_chart (e : OpenPartialHomeomorph X (ℝ × D))
    (he : ∀ x ∈ e.source, (e x).1 = f x)
    (hd : ContMDiffOn (𝓡 n) 𝓘(ℝ,ℝ × D) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,ℝ × D) (𝓡 n) ∞ e.symm e.target) :
    Nonempty (LocalShift n f e.source) := by
  let H (q : X × ℝ) := e q.1 + (q.2,(0:D))
  have hz (x : X) : H (x,0) = e x := by simp [H]
  have hh (q : X × ℝ) (hq : q.1 ∈ e.source) :
      ContMDiffAt (timeModel n) 𝓘(ℝ,ℝ × D) ∞ H q :=
    ((hd.contMDiffAt (e.open_source.mem_nhds hq)).comp q contMDiffAt_fst).add
      (contMDiffAt_snd.prodMk_space contMDiffAt_const)
  have hm (x : X) (hx : x ∈ e.source) : ∀ᶠ q in 𝓝 (x,(0:ℝ)), q.1 ∈ e.source ∧ H q ∈ e.target :=
    ((e.open_source.preimage continuous_fst).eventually_mem hx).and
      ((hh _ hx).continuousAt.eventually
        (e.open_target.eventually_mem (by rw [hz]; exact e.map_source hx)))
  refine ⟨⟨e.symm ∘ H,fun x hx => by rw [comp_apply,hz,e.left_inv hx],?_,?_⟩⟩
  · intro x hx
    filter_upwards [hm x hx] with q hq
    exact (hi.contMDiffAt (e.open_target.mem_nhds hq.2)).comp q (hh _ hq.1)
  intro x hx
  filter_upwards [hm x hx] with q hq
  rw [comp_apply,← he _ (e.map_target hq.2),e.right_inv hq.2]
  exact congrArg (· + q.2) (he _ hq.1)

variable [IsManifold (𝓡 n) ∞ X]

theorem at_regular (hf : Smooth n f) (hr : ¬ Critical n f x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (LocalShift n f U) := by
  let c := chart n x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hn : fderiv ℝ (f ∘ c.symm) (c x) ≠ 0 := mt (critical_iff hf hx).mpr hr
  have hs : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    fun _ hz => (local_smooth hf hz).contDiffWithinAt
  obtain ⟨A,hA⟩ := Sard.linear_split hn
  have ha : Surjective (fderiv ℝ (f ∘ c.symm) (c x)) := by
    intro t
    exact ⟨A.symm (t,0),by rw [← hA,A.apply_symm_apply]⟩
  have dim := A.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at dim
  obtain ⟨e,he,hx',_,hc,hd⟩ := Sard.product_chart c.open_target hs (c.map_source hx) ha dim
  let b := c.trans e
  refine ⟨b.source,b.open_source,⟨hx,hx'⟩,of_chart b ?_ ?_ ?_⟩
  · intro y hy
    change (e (c y)).1 = f y
    rw [he,comp_apply,c.left_inv hy.1]
  · intro y hy
    have h : ContDiffAt ℝ ∞ e (c y) := hc.contDiffAt (e.open_source.mem_nhds hy.2)
    exact (h.contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.1))).contMDiffWithinAt
  · intro z hz
    exact ((contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.2)).comp z
      (hd.contDiffAt (e.open_target.mem_nhds hz.1)).contMDiffAt).contMDiffWithinAt

variable [T2Space X] [SecondCountableTopology X]

theorem extend (L : LocalShift n f U) (hu : IsOpen U) (hk : IsClosed K) (hs : K ⊆ U) :
    ∃ G : Shift n X, K ⊆ G.exactSet f ∧ ∀ x ∈ K, G.go =ᶠ[𝓝 (x,(0:ℝ))] L.go := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (E n) X
  obtain ⟨b,hb,hb',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := ⊤) hu.isClosed_compl hk (disjoint_compl_left.mono_right hs)
  let H (q : X × ℝ) := (q.1,b q.1 * q.2)
  let F (q : X × ℝ) := if q.1 ∈ U then L.go (H q) else q.1
  have hh : ContMDiff (timeModel n) (timeModel n) ∞ H :=
    fun q => contMDiffAt_fst.prodMk (((b.contMDiff _).comp q contMDiffAt_fst).smul contMDiffAt_snd)
  have hz (x : X) : H (x,0) = (x,0) := by simp [H]
  have hF (x : X) : F (x,0) = x := by
    by_cases hx : x ∈ U
    · simp [F,hx,hz,L.center x hx]
    simp [F,hx]
  have hn (x : X) : ∀ᶠ q in 𝓝 (x,(0:ℝ)), ContMDiffAt (timeModel n) (𝓡 n) ∞ F q := by
    by_cases hx : x ∈ U
    · have ht := (hh (x,0)).continuousAt.tendsto
      rw [hz] at ht
      filter_upwards [ht.eventually (L.smooth x hx),(hu.preimage continuous_fst).eventually_mem hx]
        with q hq hq'
      refine (hq.comp q (hh q)).congr_of_eventuallyEq ?_
      filter_upwards [(hu.preimage continuous_fst).eventually_mem hq'] with r hr
      exact ite_eq_left hr
    have h₀ : ∀ᶠ y in 𝓝 x, b y = 0 := hb.filter_mono (nhds_le_nhdsSet hx)
    have he : F =ᶠ[𝓝 (x,(0:ℝ))] Prod.fst := by
      filter_upwards [continuousAt_fst.eventually h₀] with q hq
      by_cases h : q.1 ∈ U
      · simp [F,h,H,hq,L.center _ h]
      simp [F,h]
    exact (eventually_eventually_nhds.mpr he).mono fun _ h =>
      contMDiffAt_fst.congr_of_eventuallyEq h
  have he (x : X) (hx : x ∈ K) : F =ᶠ[𝓝 (x,(0:ℝ))] L.go := by
    have h₁ : ∀ᶠ y in 𝓝 x, b y = 1 := hb'.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [continuousAt_fst.eventually h₁,
      (hu.preimage continuous_fst).eventually_mem (hs hx)] with q hq hq'
    have h : q.1 ∈ U := hq'
    simp [F,H,h,hq]
  refine ⟨⟨F,hF,hn⟩,?_,he⟩
  intro x hx
  filter_upwards [he x hx,L.change x (hs hx)] with q hq hq'
  exact (congrArg f hq).trans hq'

end LocalShift

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem Shift.complete (F : Shift n X) (hf : Smooth n f)
    (hk : IsCompact K) (hr : ∀ x ∈ K, ¬ Critical n f x) :
    ∃ G : Shift n X, K ⊆ G.exactSet f ∧ ∀ x ∈ F.exactSet f, G.go =ᶠ[𝓝 (x,(0:ℝ))] F.go := by
  apply F.correct_compact hf hk
  intro x hx
  obtain ⟨U,hu,hx',⟨L⟩⟩ := LocalShift.at_regular hf (hr x hx)
  obtain ⟨G,hG,_⟩ := L.extend hu isClosed_singleton (singleton_subset_iff.mpr hx')
  exact ⟨G,hG rfl⟩

end TwoLink.External.Morse
