module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative smoothing with compact support

A continuous map is smoothed near a chosen compact set. The compact
support of the change stays inside a prescribed open set. In the
transition region the original map is already smooth.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RelativeSmooth

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {U V W K : Set E} {ε : ℝ}

lemma compact_approx (hk : IsCompact K) (hf : ∀ x ∈ K, ContinuousAt f x) (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  classical
  let t (x : E) := if x ∈ K then ball (f x) ε else univ
  have ht (x : E) : Convex ℝ (t x) := by
    unfold t
    split
    · exact convex_ball _ _
    · exact convex_univ
  have hl (x : E) : ∃ c : F, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x,?_⟩
    by_cases hx : x ∈ K
    · filter_upwards [(hf x hx).eventually (ball_mem_nhds _ hε)] with y hy
      unfold t
      split
      · exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)
      · exact mem_univ _
    · filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      unfold t
      rw [ite_eq_right hy]
      exact mem_univ _
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ,E)
    (n := ⊤) ht hl
  refine ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => ?_⟩
  simpa [t,hx,mem_ball,dist_eq_norm] using hg x

lemma cutoff (hk : IsCompact K) (hv : IsOpen V) (h : K ⊆ V) :
    ∃ (C : Set E) (b : E → ℝ), IsCompact C ∧ C ⊆ V ∧ ContDiff ℝ ∞ b ∧
      K ⊆ interior {x | b x = 1} ∧ (∀ x ∉ C, b x = 0) ∧ ∀ x, b x ∈ Icc 0 1 := by
  obtain ⟨C,hc,hi,hs⟩ := exists_compact_between hk hv h
  obtain ⟨b,hb,hz,hb'⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E)
    (n := ⊤) hk.isClosed hi
  exact ⟨C,b,hc,hs,contMDiff_iff_contDiff.mp b.contMDiff,fun _ hx =>
    mem_interior_iff_mem_nhds.mpr (hb.filter_mono (nhds_le_nhdsSet hx)),hz,hb'⟩

lemma cutoff_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : F} (hv : ‖v‖ < ε) :
    ‖t • v‖ < ε := by
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv

theorem smooth (hu : IsOpen U) (hf : ContinuousOn f U) (hv : IsOpen V) (hvu : V ⊆ U)
    (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ f W)
    (hk : IsCompact K) (h : K ⊆ V ∪ W) (hε : 0 < ε) :
    ∃ (g : E → F) (C O : Set E), IsCompact C ∧ C ⊆ V ∧ EqOn g f Cᶜ ∧
      ContinuousOn g U ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen O ∧ K ⊆ O ∧ O ⊆ C ∪ W ∧ ContDiffOn ℝ ∞ g O := by
  obtain ⟨C,b,hc,hcv,hb,hi,hz,hr⟩ := cutoff (hk.inter_right hw.isClosed_compl)
    hv (fun _ hx => (h hx.1).resolve_right hx.2)
  obtain ⟨q,hq,ha⟩ := compact_approx hc
    (fun _ hx => hf.continuousAt (hu.mem_nhds (hvu (hcv hx)))) hε
  let g (x : E) := f x + b x • (q x - f x)
  let O := interior {x | b x = 1}
  have he (x : E) (hx : x ∉ C) : g x = f x := by simp [g,hz x hx]
  refine ⟨g,C,O ∪ W,hc,hcv,fun x hx => he x hx,
    hf.add (hb.continuous.continuousOn.smul (hq.continuous.continuousOn.sub hf)),
    ?_,isOpen_interior.union hw,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · unfold g
      rw [add_sub_cancel_left]
      exact cutoff_bound (hr x) (ha x hx)
    simpa [he x hx] using hε
  · intro x hx
    by_cases h' : x ∈ W
    · exact Or.inr h'
    exact Or.inl (hi ⟨hx,h'⟩)
  · rintro x (hx|hx)
    · left
      by_contra hn
      exact zero_ne_one ((hz x hn).symm.trans (interior_subset hx))
    exact Or.inr hx
  · rintro x (hx|hx)
    · apply ContDiffAt.contDiffWithinAt
      refine hq.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      change b y = 1 at hy
      simp [g,hy]
    · have hd := hs.contDiffAt (hw.mem_nhds hx)
      exact (hd.add (hb.contDiffAt.smul (hq.contDiffAt.sub hd))).contDiffWithinAt

end TwoLink.External.RelativeSmooth
