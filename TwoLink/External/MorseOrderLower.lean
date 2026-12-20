module

public import TwoLink.External.MorseOrderBuffer

/-!
# Bypassing a critical point by moving its protected disk

A small center w(t) is allowed to move strictly above the critical level.
The cutoff is zero near the critical point and one off the disk. Moving
the negative coordinates in step with w keeps the cutoff constant.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

open Hyperbola

namespace Normal

variable (N : Normal n f x) {d : ℝ}

open scoped Classical

def lowerWeight (w : ℝ → E N.index) (δ : ℝ) (z : X) : ℝ :=
  if z ∈ N.e.source then rise δ (‖(N.e z).1-w (f z)‖^2) else 1

variable {δ : ℝ} {w : ℝ → E N.index}

lemma lower_eq (w : ℝ → E N.index) (δ : ℝ) (hy : y ∈ N.e.source) :
    N.lowerWeight w δ =ᶠ[𝓝 y] fun z => rise δ (‖(N.e z).1-w (f z)‖^2) :=
  (N.e.open_source.eventually_mem hy).mono fun _ hz => ite_eq_left hz

lemma lower_bound (w : ℝ → E N.index) (δ : ℝ) (y : X) : N.lowerWeight w δ y ∈ Icc 0 1 := by
  unfold lowerWeight
  split
  · exact rise_bound _ _
  exact right_mem_Icc.mpr zero_le_one

lemma lower_at (hf : Smooth n f) (hw : ContDiff ℝ ∞ w) (h₀ : w (f x) = 0)
    (hδ : 0 < δ) : ∀ᶠ z in 𝓝 x, N.lowerWeight w δ z = 0 := by
  have ht : ‖(N.e x).1-w (f x)‖^2 < δ := by simpa [N.zero,h₀] using hδ
  filter_upwards [N.lower_eq w δ N.mem,(N.lower_smooth hw hf N.mem).continuousAt.eventually
    (gt_mem_nhds ht)] with z he hz
  rw [he,rise_zero hδ (le_of_lt hz)]

private lemma close {k : ℕ} {u v : E k} (hv : ‖v‖^2 ≤ d/4)
    (hu : ‖u-v‖^2 ≤ d/4) : ‖u‖^2 ≤ d := by
  have h : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by simpa using norm_add_le (u-v) v
  nlinarith [sq_le_sq₀ (norm_nonneg u) (add_nonneg (norm_nonneg (u-v)) (norm_nonneg v))
    |>.mpr h,sq_nonneg (‖u-v‖-‖v‖)]

lemma lower_off [T2Space X] (hf : Smooth n f) (hd : N.Fits (4*d))
    (hw : ∀ t, ‖w t‖^2 ≤ d/4) (hδ : 0 < δ)
    (hs : 2*δ ≤ d/4) (hy : f y ≤ f x+d) (hb : y ∉ N.buffer d) :
    ∀ᶠ z in 𝓝 y, N.lowerWeight w δ z = 1 := by
  have ht : f y < f x+2*d := by linarith
  filter_upwards [(N.buffer_compact hd).isClosed.isOpen_compl.mem_nhds hb,
    hf.continuous.continuousAt.eventually (gt_mem_nhds ht)] with z hz ht'
  unfold lowerWeight
  split
  · next h =>
      apply rise_one hδ
      by_contra! hn
      exact hz (N.buffered_bottom h (le_of_lt ht') (close (hw _) (hn.le.trans hs)))
  rfl

lemma lower_down [IsManifold (𝓡 n) ∞ X] (hδ : 0 < δ) (hy : y ∈ N.e.source)
    (hr : ¬ Critical n f y) (hf : Smooth n f)
    (hw : ContDiff ℝ ∞ w) (hz : ∀ t ≤ f x, ∀ᶠ s in 𝓝 t, w s = 0) :
    Descends n f (N.lowerWeight w δ) y := by
  by_cases hv : (N.e y).2 ≠ 0
  · let u (t : ℝ) := (N.e y).1-w (f y) + w (f y+t)
    have hu : ContDiff ℝ ∞ u :=
      contDiff_const.add (hw.comp (contDiff_const.add contDiff_id))
    obtain ⟨L,hL⟩ := N.positive_motion hy hv hu.contDiffAt (by simp [u])
    apply Descends.along L (c := rise δ (‖(N.e y).1-w (f y)‖^2))
    filter_upwards [hL,L.height] with t ht he
    rw [lowerWeight,ite_eq_left ht.1,ht.2,he,show u t-w (f y+t) = _ from add_sub_cancel_right _ _]
  have hv' := not_not.mp hv
  by_cases hu : (N.e y).1 ≠ 0
  · obtain ⟨L,hL⟩ := N.negative_motion hy hu
    let g (t : ℝ) := rise δ (‖(N.e y).1‖^2-t)
    have hs : ContDiff ℝ ∞ g := (rise_smooth _).comp (contDiff_const.sub contDiff_id)
    have hm : Antitone g :=
      fun _ _ h => rise_mono hδ (sub_le_sub le_rfl h)
    have h₂ := N.chart_height hy
    rw [height,hv',norm_zero] at h₂
    have hy' : f y ≤ f x := by linarith [sq_nonneg ‖(N.e y).1‖]
    have hc : ContinuousAt (fun t : ℝ => f (L.path t)) 0 :=
      hf.continuous.continuousAt.comp L.smooth.continuousAt
    have h₀ : ∀ᶠ t in 𝓝 (0:ℝ), w (f (L.path t)) = 0 :=
      hc.eventually (by dsimp only; rw [L.zero]; exact hz _ hy')
    apply Descends.negative L hs hm
    filter_upwards [hL,L.height,h₀] with t ht he hw'
    have h₁ := N.chart_height ht.1
    rw [height,ht.2,hv',norm_zero,he] at h₁
    rw [lowerWeight,ite_eq_left ht.1,hw',sub_zero,show ‖(N.e (L.path t)).1‖^2 =
      ‖(N.e y).1‖^2-t by linarith]
  have h : N.e y = N.e x := (Prod.ext (not_not.mp hu) hv').trans N.zero.symm
  have he := N.e.toPartialEquiv.injOn hy N.mem h
  subst y
  exact Descends.const hf hr (N.lower_at hf hw (hz _ le_rfl).self_of_nhds hδ)

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

def lowerMask (hf : Smooth n f) (hd : N.Fits (4*d))
    (hw : ContDiff ℝ ∞ w) (hz : ∀ t ≤ f x, ∀ᶠ s in 𝓝 t, w s = 0)
    (hb : ∀ t, ‖w t‖^2 ≤ d/4) (hδ : 0 < δ) (hs : 2*δ ≤ d/4) :
    Mask n f (Icc (f x-d) (f x+d)) where
  w := N.lowerWeight w δ
  bound := N.lower_bound w δ
  smooth y hy := by
    by_cases ha : y ∈ N.buffer d
    · have hm := N.buffer_subset hd ha
      exact ((rise_smooth δ).contDiffAt.contMDiffAt.comp y
        (N.lower_smooth hw hf hm)).congr_of_eventuallyEq (N.lower_eq w δ hm)
    exact (contMDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      (N.lower_off hf hd hb hδ hs hy.2 ha)
  down y hy hr := by
    by_cases ha : y ∈ N.buffer d
    · exact N.lower_down hδ (N.buffer_subset hd ha) hr hf hw hz
    exact Descends.const hf hr (N.lower_off hf hd hb hδ hs hy.2 ha)

end Normal
end TwoLink.External.Morse
