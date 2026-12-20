module

public import TwoLink.External.CurveSmooth

/-!
# Rounding the end of a curve inside a tube

Freeze the incoming curve over a short interval and continue vertically
to the core. The scalar height controls regularity and prevents any new
self-intersections after the start of this interval.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X]
variable (T : Tube X) (γ : ℝ → X) (c e : ℝ)

def tail (t : ℝ) :=
  T.map (T.base (γ (pause c e t)), T.scalar (γ (pause c e t)) + rise c e t)

def rounded (t : ℝ) := if t < c then γ t else T.tail γ c e t

def finish := c - T.scalar (γ e)

variable {T γ c e} {t : ℝ}

lemma rounded_before (ht : t < c) : T.rounded γ c e t = γ t := ite_eq_left ht

lemma rounded_after (ht : c ≤ t) : T.rounded γ c e t = T.tail γ c e t := ite_eq_right ht.not_gt

lemma tail_before (hc : c < e) (ht : t ≤ c) (h : γ t ∈ range T.map) :
    T.tail γ c e t = γ t := by
  rw [tail,pause_before hc ht,rise_before hc ht,add_zero]
  exact T.coord_right h

lemma rounded_vertical (hc : c < e) (ht : e ≤ t) :
    T.rounded γ c e t = T.map (T.base (γ e), t - T.finish γ c e) := by
  rw [rounded_after (hc.le.trans ht),tail,pause_after hc ht,rise_after hc ht,finish]
  congr 2
  ring

lemma rounded_tail (hc : c < e) (ht : c ≤ t) (h : γ c ∈ range T.map)
    (hγ : ContinuousAt γ c) :
    T.rounded γ c e =ᶠ[𝓝 t] T.tail γ c e := by
  rcases ht.eq_or_lt with rfl|ht
  · filter_upwards [hγ.eventually (T.emb.isOpen_range.mem_nhds h)] with v hv
    rcases lt_or_ge v c with h|h
    · exact (rounded_before h).trans (tail_before hc h.le hv).symm
    · exact rounded_after h
  · filter_upwards [Ioi_mem_nhds ht] with v hv
    exact rounded_after (le_of_lt hv)

lemma height_tail (T : Tube X) (γ : ℝ → X) (b : Sphere 1) (c e t : ℝ) :
    T.height b (T.tail γ c e t) =
      (T.height b ∘ γ) (pause c e t) + rise c e t := by
  rw [tail,height_map,comp_apply,height]
  ring

variable [ChartedSpace (E 2) X] {b : Sphere 1}

/-- The short incoming piece used for the transition. -/
structure Exit (T : Tube X) (b : Sphere 1) (γ : ℝ → X) (c e : ℝ) : Prop where
  lt : c < e
  inside : ∀ u ∈ Icc c e, γ u ∈ range T.map
  smooth : ∀ u ∈ Icc c e, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ u
  speed : ∀ u ∈ Icc c e, 0 < deriv (T.height b ∘ γ) u

namespace Exit

variable (h : T.Exit b γ c e)

include h

lemma same (ht : c ≤ t) : T.rounded γ c e =ᶠ[𝓝 t] T.tail γ c e :=
  rounded_tail h.lt ht (h.inside _ (left_mem_Icc.mpr h.lt.le))
    (h.smooth _ (left_mem_Icc.mpr h.lt.le)).continuousAt

lemma smooth_tail (hT : T.Smooth) (ht : c ≤ t) :
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ (T.rounded γ c e) t := by
  have hm := pause_mem h.lt ht
  have hγ := (h.smooth _ hm).comp t ((pause_smooth c e).contMDiff t)
  have hi := h.inside _ hm
  apply ContMDiffAt.congr_of_eventuallyEq _ (h.same ht)
  exact (hT _).contMDiffAt.comp t (((hT.base hi).comp t hγ).prodMk
    (((hT.scalar hi).comp t hγ).add ((rise_smooth c e).contMDiff t)))

lemma height_deriv (hT : T.Smooth) (ht : c ≤ t) :
    0 < deriv (T.height b ∘ T.rounded γ c e) t := by
  have he : T.height b ∘ T.rounded γ c e =ᶠ[𝓝 t]
      fun u => (T.height b ∘ γ) (pause c e u) + rise c e u := by
    filter_upwards [h.same ht] with u hu
    rw [comp_apply,hu,height_tail]
  have hm := pause_mem h.lt ht
  have hd := (hT.height b (h.inside _ hm)).comp _ (h.smooth _ hm)
  rw [he.deriv_eq]
  exact rounded_speed h.lt ht
    ((contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)) (h.speed _ hm)

lemma regular_tail (hT : T.Smooth) (ht : c ≤ t) : RegularAt (T.rounded γ c e) t := by
  have hi : T.rounded γ c e t ∈ range T.map := by
    rw [rounded_after ht]
    exact mem_range_self _
  exact RegularAt.of_deriv (h.smooth_tail hT ht) (hT.height b hi) (h.height_deriv hT ht)

lemma strict (hT : T.Smooth) : StrictMonoOn (T.height b ∘ T.rounded γ c e) (Ici c) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_
    (fun _ ht => h.height_deriv hT (interior_subset ht))
  intro t ht
  have hi : T.rounded γ c e t ∈ range T.map := by
    rw [rounded_after ht]
    exact mem_range_self _
  exact ((hT.height b hi).comp _ (h.smooth_tail hT ht)).continuousAt.continuousWithinAt

lemma higher (hT : T.Smooth) (ht : c ≤ t) :
    T.height b (γ c) ≤ T.height b (T.rounded γ c e t) := by
  have he : T.rounded γ c e c = γ c :=
    (h.same le_rfl).eq_of_nhds.trans (tail_before h.lt le_rfl
      (h.inside _ (left_mem_Icc.mpr h.lt.le)))
  have hh := (h.strict hT).monotoneOn (show c ∈ Ici c from le_rfl) ht ht
  rwa [comp_apply,he,comp_apply] at hh

end Exit
end TwoLink.External.Curve.Tube
