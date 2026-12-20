module

public import TwoLink.External.CurveAxis

/-!
# Joining oriented rectangles across a shared parameter
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Axis

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {γ : ℝ → X} {p : Prop} {O : Orientation X} {a b c t : ℝ}
  {f g : ℝ × ℝ → X}

def cut (f g : ℝ × ℝ → X) (c : ℝ) (z : ℝ × ℝ) := if z.1 < c then f z else g z

omit [TopologicalSpace X] [ChartedSpace (E 2) X] in
lemma cut_left (f g : ℝ × ℝ → X) (h : t < c) : cut f g c =ᶠ[𝓝 (t,0)] f := by
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with z hz
  exact ite_eq_left hz

omit [TopologicalSpace X] [ChartedSpace (E 2) X] in
lemma cut_right (f g : ℝ × ℝ → X) (h : c < t) : cut f g c =ᶠ[𝓝 (t,0)] g := by
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with z hz
  exact ite_eq_right (not_lt.mpr hz.le)

lemma cut_axis (hf : ∀ t ∈ Icc a c, Axis O p γ f t)
    (hg : ∀ t ∈ Icc c b, Axis O p γ g t) (he : f =ᶠ[𝓝 (c,0)] g) :
    ∀ t ∈ Icc a b, Axis O p γ (cut f g c) t := by
  intro t ht
  rcases lt_trichotomy t c with h|rfl|h
  · exact (hf t ⟨ht.1,h.le⟩).congr (cut_left f g h)
  · apply (hf t ⟨ht.1,le_rfl⟩).congr
    filter_upwards [he] with z hz
    simp [cut,hz]
  · exact (hg t ⟨h.le,ht.2⟩).congr (cut_right f g h)

theorem splice (hl : a < c) (hr : c < b)
    (hf : ∀ t ∈ Icc a c, Axis O p γ f t) (hg : ∀ t ∈ Icc c b, Axis O p γ g t) :
    ∃ h, (∀ t ∈ Icc a b, Axis O p γ h t) ∧
      h =ᶠ[𝓝 (a,0)] f ∧ h =ᶠ[𝓝 (b,0)] g := by
  have h := hf c ⟨hl.le,le_rfl⟩
  obtain ⟨u,hs,ha,he,hd⟩ := h.transition (hg c ⟨le_rfl,hr.le⟩)
  have ht : Tendsto (fun t => (t,(0:ℝ))) (𝓝 c) (𝓝 (c,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hp : ∀ᶠ z in 𝓝 (c,(0:ℝ)), 0 < LinearMap.det (fderiv ℝ u z).toLinearMap := by
    have hc := (hs.self_of_nhds.continuousAt_fderiv (by simp))
    simp_rw [det_plane] at hd ⊢
    exact (show ContinuousAt (fun z => (fderiv ℝ u z (1,0)).1 * (fderiv ℝ u z (0,1)).2 -
      (fderiv ℝ u z (0,1)).1 * (fderiv ℝ u z (1,0)).2) (c,0) by fun_prop).eventually (lt_mem_nhds hd)
  have hN := (eventually_mem_set.mpr (Ioo_mem_nhds hl hr)).and (h.near.and ((ht.eventually hs.eventually_nhds).and
    (ha.eventually_nhds.and ((ht.eventually hp).and (ht.eventually he.eventually_nhds)))))
  obtain ⟨q,r,⟨hq,hr'⟩,hqr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨s,hqs,hsc⟩ := exists_between hq
  obtain ⟨v,hcv,hvr⟩ := exists_between hr'
  have hsv := hsc.trans hcv
  have hs' : s ∈ Ioo q r := ⟨hqs,hsc.trans hr'⟩
  have hv' : v ∈ Ioo q r := ⟨hq.trans hcv,hvr⟩
  have has := (hqr hs').1.1
  have hvb := (hqr hv').1.2
  obtain ⟨l,hsl,hlc⟩ := exists_between hsc
  obtain ⟨w,hcw,hwv⟩ := exists_between hcv
  have hlw := hlc.trans hcw
  let β := fun z : ℝ × ℝ => blend l w z.1
  let k := f ∘ axisBlend β u
  have hk : ∀ t ∈ Icc s v, Axis O p γ k t := by
    intro t ht'
    obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ := hqr (Icc_subset_Ioo hqs hvr ht')
    exact h₁.interpolate h₂ h₃ h₄ ((blend_smooth l w).comp contDiff_fst)
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hfk : f =ᶠ[𝓝 (s,0)] k := by
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hsl)] with z hz
    simp [k,axisBlend,β,blend_before hlw hz.le]
  have hkg : k =ᶠ[𝓝 (v,0)] g := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hwv),
      (hqr hv').2.2.2.2.2] with z hz hz'
    rw [hz']
    simp [k,axisBlend,β,blend_after hlw hz.le]
  have hf' := cut_axis (fun t ht' => hf t ⟨ht'.1,ht'.2.trans hsc.le⟩) hk hfk
  exact ⟨_,cut_axis hf' (fun t ht' => hg t ⟨hcv.le.trans ht'.1,ht'.2⟩)
      ((cut_right _ _ hsv).trans hkg),
    (cut_left _ _ (has.trans hsv)).trans (cut_left _ _ has),cut_right _ _ hvb⟩

end TwoLink.External.Curve.Axis
