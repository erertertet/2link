module

public import TwoLink.External.MorseCancelStripe

/-!
# Smoothly truncated squared distance from the central curve
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold
open Hyperbola

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]

variable {δ s : ℝ}

def fade (δ s : ℝ) := 1-rise δ s

lemma fade_bound (δ s : ℝ) : fade δ s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (rise_bound _ _).2,sub_le_self _ (rise_bound _ _).1⟩

lemma fade_smooth (δ : ℝ) : ContDiff ℝ ∞ (fade δ) :=
  contDiff_const.sub (rise_smooth _)

lemma fade_small (h : 0 < δ) (hs : s ≤ δ) : fade δ s = 1 := by
  rw [fade,rise_zero h hs,sub_zero]

lemma fade_big (h : 0 < δ) (hs : 2*δ ≤ s) : fade δ s = 0 := by
  rw [fade,rise_one h hs,sub_self]

lemma fade_active (h : 0 < δ) (hs : 0 < fade δ s) : s < 2*δ :=
  lt_of_not_ge fun hh => hs.ne' (fade_big h hh)

lemma fade_deriv (h : 0 < δ) (s : ℝ) : ∃ j ≤ 0, HasDerivAt (fade δ) j s :=
  ⟨_,neg_nonpos.mpr (rise_mono h).deriv_nonneg,
    ((rise_smooth δ).differentiable (by simp) s).hasDerivAt.const_sub 1⟩

def sat (δ s : ℝ) := mix (fade (2*δ) s) (4*δ) s

lemma sat_smooth (δ : ℝ) : ContDiff ℝ ∞ (sat δ) :=
  ((contDiff_const.sub (fade_smooth _)).mul contDiff_const).add
    ((fade_smooth _).mul contDiff_id)

lemma sat_low (h : 0 < δ) (hs : s ≤ 2*δ) : sat δ s = s := by
  rw [sat,fade_small (by positivity) hs,mix_right]

lemma sat_high (h : 0 < δ) (hs : 4*δ ≤ s) : sat δ s = 4*δ := by
  rw [sat,fade_big (by positivity) (by linarith : 2*(2*δ) ≤ s),mix_left]

lemma sat_bound (h : 0 < δ) (hs : 0 ≤ s) : sat δ s ∈ Icc 0 (4*δ) := by
  rcases le_total s (4*δ) with ht|ht
  · exact mix_range (fade_bound _ _) ⟨by positivity,le_rfl⟩ ⟨hs,ht⟩
  rw [sat_high h ht]
  exact ⟨by positivity,le_rfl⟩

lemma sat_lt (h : 0 < δ) (hs : sat δ s < 2*δ) : s < 2*δ := by
  by_contra! ht
  exact hs.not_ge (mix_lower (fade_bound _ _) (by linarith : 2*δ ≤ 4*δ) ht)

namespace Stripe

variable (T U : Stripe X) {x v : E 1} {q : Sphere 1} {z : X} {δ : ℝ}

open scoped Classical

def square (δ : ℝ) (z : X) :=
  if z ∈ T.patch then sat δ (‖T.read z‖^2) else 4*δ

structure Radius (δ : ℝ) : Prop where
  positive : 0 < δ
  size : 16*δ ≤ T.d
  small : 4*δ ≤ 1
  width : 4*δ < (limit T.d)^2

lemma small_radius : ∀ᶠ δ in 𝓝[>] (0:ℝ), T.Radius δ := by
  have hs : 0 < (limit T.d)^2/4 := by have := limit_pos T.pos; positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < T.d/16 by have := T.pos; positivity),
    Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num),Ioo_mem_nhdsGT hs] with δ h h₁ h₂ h₃
  exact ⟨h,by linarith [h₁.2],by linarith [h₂.2],by linarith [h₃.2]⟩

lemma square_eq (δ : ℝ) (h : z ∈ T.patch) :
    T.square δ =ᶠ[𝓝 z] fun y => sat δ (‖T.read y‖^2) :=
  (T.patch_open.eventually_mem h).mono (fun _ hy => ite_eq_left hy)

namespace Radius

variable {T : Stripe X} (H : T.Radius δ)

include H

lemma small_norm (hx : ‖x‖^2 ≤ 4*δ) : ‖x‖ < limit T.d :=
  (sq_lt_sq₀ (norm_nonneg _) (limit_pos T.pos).le).mp (hx.trans_lt H.width)

lemma square_bound (z : X) : T.square δ z ∈ Icc 0 (4*δ) := by
  by_cases hz : z ∈ T.patch
  · rw [(T.square_eq δ hz).self_of_nhds]
    exact sat_bound H.positive (sq_nonneg _)
  rw [square,ite_eq_right hz]
  exact ⟨by linarith [H.positive],le_rfl⟩

lemma square_small (hz : T.square δ z < 2*δ) :
    z ∈ T.patch ∧ ‖T.read z‖^2 < 2*δ ∧ T.square δ z = ‖T.read z‖^2 := by
  unfold square at *
  split at hz
  · next h =>
      have hh := sat_lt H.positive hz
      exact ⟨h,hh,by rw [ite_eq_left h,sat_low H.positive hh.le]⟩
  linarith [H.positive]

lemma square_draw (hx : ‖x‖^2 ≤ 2*δ) (q : Sphere 1) :
    T.square δ (T.draw x q) = ‖x‖^2 := by
  have hh : ‖x‖ < limit T.d := H.small_norm (by linarith [H.positive])
  rw [square,ite_eq_left (T.draw_mem _ _),T.read_draw hh,sat_low H.positive hx]

lemma square_germ (hz : z ∈ T.patch) (hh : ‖T.read z‖^2 < 2*δ) :
    T.square δ =ᶠ[𝓝 z] fun y => ‖T.read y‖^2 := by
  have hc := (T.read_smooth hz).continuousAt.norm.pow 2
  filter_upwards [T.square_eq δ hz,hc.eventually (gt_mem_nhds hh)] with y hy h
  exact hy.trans (sat_low H.positive (le_of_lt h))

lemma square_smooth [T2Space X] : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (T.square δ) := by
  intro y
  by_cases hy : y ∈ T.patch
  · have hs : ContDiff ℝ ∞ (fun v : E 1 => sat δ (‖v‖^2)) :=
      (sat_smooth δ).comp (contDiff_id.norm_sq ℝ)
    exact (hs.contDiffAt.contMDiffAt.comp y (T.read_smooth hy)).congr_of_eventuallyEq (T.square_eq δ hy)
  have hw : Real.sqrt (4*δ) < limit T.d :=
    (Real.sqrt_lt (by have := H.positive; positivity : (0:ℝ) ≤ 4*δ) (limit_pos T.pos).le).mpr H.width
  have hn : y ∉ {z ∈ T.patch | ‖T.read z‖ ≤ Real.sqrt (4*δ)} := fun h => hy h.1
  apply (contMDiffAt_const (c := 4*δ)).congr_of_eventuallyEq
  filter_upwards [(T.compact_strip hw).isClosed.isOpen_compl.eventually_mem hn] with z hz
  unfold square
  split
  · next h =>
      apply sat_high H.positive
      exact ((Real.sqrt_lt (by have := H.positive; positivity : (0:ℝ) ≤ 4*δ)
        (norm_nonneg (T.read z))).mp (lt_of_not_ge (fun hh => hz ⟨h,hh⟩))).le
  rfl

end Radius
end Stripe
end TwoLink.External.Morse.Cancellation
