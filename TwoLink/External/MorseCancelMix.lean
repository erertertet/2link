module

public import TwoLink.External.MorseOrderGlue

/-!
# Scalar interpolation for a cancelling pair
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology Manifold
open Set Filter Function

/-- Interpolation from x to y. -/
def mix (t x y : ℝ) := (1-t)*x+t*y

@[simp] lemma mix_left (x y : ℝ) : mix 0 x y = x := by simp [mix]
@[simp] lemma mix_right (x y : ℝ) : mix 1 x y = y := by simp [mix]

variable {s x y a b : ℝ}

lemma mix_lower (hs : s ∈ Icc 0 1) (hx : a ≤ x) (hy : a ≤ y) : a ≤ mix s x y := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left hy hs.1]

lemma mix_upper (hs : s ∈ Icc 0 1) (hx : x ≤ b) (hy : y ≤ b) : mix s x y ≤ b := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left hy hs.1]

lemma mix_range (hs : s ∈ Icc 0 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    mix s x y ∈ Icc a b :=
  ⟨mix_lower hs hx.1 hy.1,mix_upper hs hx.2 hy.2⟩

lemma mix_pos (hs : s ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) : 0 < mix s x y :=
  (lt_min hx hy).trans_le (mix_lower hs (min_le_left _ _) (min_le_right _ _))

lemma mix_neg (hs : s ∈ Icc 0 1) (hx : x < 0) (hy : y < 0) : mix s x y < 0 :=
  (mix_upper hs (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx hy)

lemma mix_deriv {s x y : ℝ → ℝ} {t p q r : ℝ}
    (hs : HasDerivAt s p t) (hx : HasDerivAt x q t) (hy : HasDerivAt y r t) :
    HasDerivAt (fun z => mix (s z) (x z) (y z)) (mix (s t) q r + p*(y t-x t)) t := by
  convert! (((hs.const_sub 1).mul hx).add (hs.mul hy)) using 1
  unfold mix
  ring

lemma mix_smooth {Y E H : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H Y] {I : ModelWithCorners ℝ E H}
    {s x y : Y → ℝ} {t : Y}
    (hs : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ s t) (hx : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ x t)
    (hy : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ y t) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => mix (s z) (x z) (y z)) t :=
  (((contMDiffAt_const (c := (1:ℝ))).sub hs).smul hx).add (hs.smul hy)

structure Ramp (a b : ℝ) where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  mono : Monotone w
  bound : ∀ t, w t ∈ Icc 0 1
  left : ∀ t ≤ a, ∀ᶠ z in 𝓝 t, w z = 0
  right : ∀ t ≥ b, ∀ᶠ z in 𝓝 t, w z = 1

namespace Ramp

lemma exists_ramp (h : a < b) : Nonempty (Ramp a b) := by
  obtain ⟨w,hs,hm,hb,h₀,h₁⟩ := ramp h
  exact ⟨⟨w,hs,hm,hb,h₀,h₁⟩⟩

variable (R : Ramp a b)

lemma hd (t : ℝ) : HasDerivAt R.w (deriv R.w t) t :=
  (R.smooth.differentiable (by simp) t).hasDerivAt

lemma flat_low {t : ℝ} (h : t ≤ a) : deriv R.w t = 0 := by
  have he : R.w =ᶠ[𝓝 t] fun _ => 0 := R.left t h
  rw [he.deriv_eq,deriv_const]

lemma flat_high {t : ℝ} (h : b ≤ t) : deriv R.w t = 0 := by
  have he : R.w =ᶠ[𝓝 t] fun _ => 1 := R.right t h
  rw [he.deriv_eq,deriv_const]

lemma rise_nonneg {t z : ℝ} (h : a < t → t < b → 0 ≤ z) : 0 ≤ deriv R.w t*z := by
  rcases le_or_gt t a with ht|ht
  · rw [R.flat_low ht,zero_mul]
  rcases le_or_gt b t with ht'|ht'
  · rw [R.flat_high ht',zero_mul]
  exact mul_nonneg R.mono.deriv_nonneg (h ht ht')

end Ramp
end TwoLink.External.Morse.Cancellation
