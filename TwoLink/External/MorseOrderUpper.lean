module

public import TwoLink.External.MorseOrderBuffer

/-!
# The descending cutoff at the critical point to be lowered

The support is a thin neighborhood of the negative disk. Its trace on
a preceding level can be made arbitrarily close to the attaching sphere.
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

def upperWeight (δ : ℝ) (z : X) : ℝ :=
  if z ∈ N.e.source then 1-rise δ (‖(N.e z).2‖^2) else 0

variable {δ : ℝ}

lemma upper_eq (δ : ℝ) (hy : y ∈ N.e.source) :
    N.upperWeight δ =ᶠ[𝓝 y] fun z => 1-rise δ (‖(N.e z).2‖^2) :=
  (N.e.open_source.eventually_mem hy).mono fun _ hz => ite_eq_left hz

lemma upper_bound (δ : ℝ) (y : X) : N.upperWeight δ y ∈ Icc 0 1 := by
  unfold upperWeight
  split
  · exact ⟨sub_nonneg.mpr (rise_bound _ _).2,sub_le_self _ (rise_bound _ _).1⟩
  exact left_mem_Icc.mpr zero_le_one

lemma upper_at (hδ : 0 < δ) : ∀ᶠ z in 𝓝 x, N.upperWeight δ z = 1 := by
  have ht : ‖(N.e x).2‖^2 < δ := by simpa [N.zero] using hδ
  filter_upwards [N.upper_eq δ N.mem,(N.upper_norm N.mem).continuousAt.eventually
    (gt_mem_nhds ht)] with z he hz
  rw [he,rise_zero hδ (le_of_lt hz),sub_zero]

lemma upper_vanish (hδ : 0 < δ) (hs : 2*δ ≤ d) (hy : f x+d ≤ f y) :
    N.upperWeight δ y = 0 := by
  unfold upperWeight
  split
  · next h =>
      have hh := N.chart_height h
      rw [height] at hh
      rw [rise_one hδ (by linarith [sq_nonneg ‖(N.e y).1‖]),sub_self]
  rfl

lemma upper_off [T2Space X] (hf : Smooth n f) (hd : N.Fits (4*d)) (hδ : 0 < δ)
    (hs : 2*δ ≤ d) (hy : f x-d ≤ f y) (hb : y ∉ N.buffer d) :
    ∀ᶠ z in 𝓝 y, N.upperWeight δ z = 0 := by
  have ht : f x-2*d < f y := by linarith
  filter_upwards [(N.buffer_compact hd).isClosed.isOpen_compl.mem_nhds hb,
    hf.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hz ht'
  unfold upperWeight
  split
  · next h =>
      rw [rise_one hδ,sub_self]
      by_contra! hn
      exact hz (N.buffered_top h (le_of_lt ht') (hn.le.trans hs))
  rfl

lemma upper_down (hδ : 0 < δ) (hy : y ∈ N.e.source) (hr : ¬ Critical n f y)
    (hf : Smooth n f) [IsManifold (𝓡 n) ∞ X] : Descends n f (N.upperWeight δ) y := by
  by_cases hu : (N.e y).1 ≠ 0
  · obtain ⟨L,hL⟩ := N.negative_motion hy hu
    apply Descends.along L (c := 1-rise δ (‖(N.e y).2‖^2))
    filter_upwards [hL] with t ht
    rw [upperWeight,ite_eq_left ht.1,ht.2]
  by_cases hv : (N.e y).2 ≠ 0
  · obtain ⟨L,hL⟩ := N.positive_motion hy hv (u := fun _ => (N.e y).1) contDiffAt_const rfl
    let g (t : ℝ) := 1-rise δ (‖(N.e y).2‖^2+t)
    have hs : ContDiff ℝ ∞ g := contDiff_const.sub
      ((rise_smooth _).comp (contDiff_const.add contDiff_id))
    have hm : Antitone g :=
      fun _ _ h => sub_le_sub le_rfl (rise_mono hδ (add_le_add le_rfl h))
    apply Descends.negative L hs hm
    filter_upwards [hL,L.height] with t ht he
    have h₁ := N.chart_height ht.1
    have h₂ := N.chart_height hy
    rw [height,ht.2,he] at h₁
    rw [height] at h₂
    rw [upperWeight,ite_eq_left ht.1,show ‖(N.e (L.path t)).2‖^2 =
      ‖(N.e y).2‖^2+t by linarith]
  have h : N.e y = N.e x := (Prod.ext (not_not.mp hu) (not_not.mp hv)).trans N.zero.symm
  have he := N.e.toPartialEquiv.injOn hy N.mem h
  subst y
  exact Descends.const hf hr (N.upper_at hδ)

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

def upperMask (hf : Smooth n f) (hd : N.Fits (4*d)) (hδ : 0 < δ)
    (hs : 2*δ ≤ d) : Mask n f (Ici (f x-d)) where
  w := N.upperWeight δ
  bound := N.upper_bound δ
  smooth y hy := by
    by_cases hb : y ∈ N.buffer d
    · have hm := N.buffer_subset hd hb
      have h₁ : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun _ => (1:ℝ)) y := contMDiffAt_const
      exact (h₁.sub ((rise_smooth δ).contDiffAt.contMDiffAt.comp y
        (N.upper_norm hm))).congr_of_eventuallyEq (N.upper_eq δ hm)
    exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (N.upper_off hf hd hδ hs hy hb)
  down y hy hr := by
    by_cases hb : y ∈ N.buffer d
    · exact N.upper_down hδ (N.buffer_subset hd hb) hr hf
    exact Descends.const hf hr (N.upper_off hf hd hδ hs hy hb)

end Normal
end TwoLink.External.Morse
