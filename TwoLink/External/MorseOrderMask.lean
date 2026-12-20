module

public import TwoLink.External.MorseOrderDirection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localizing a height drop by a descending cutoff
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}
variable {b e : X → ℝ}
variable {a c d : ℝ} {U : Set ℝ}

structure Mask (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (U : Set ℝ) where
  w : X → ℝ
  bound : ∀ x, w x ∈ Icc 0 1
  smooth : ∀ x, f x ∈ U → ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ w x
  down : ∀ x, f x ∈ U → ¬ Critical n f x → Descends n f w x

namespace Mask

variable (M : Mask n f (Ici a)) (D : Drop a r (f x))

def apply (y : X) := f y - M.w y * D.D (f y)

lemma unchanged (hf : Continuous f) (hy : f y < a) :
    M.apply D =ᶠ[𝓝 y] f := by
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  simp [apply,D.low _ (le_of_lt hz)]

lemma apply_smooth (hf : Smooth n f) : Smooth n (M.apply D) := by
  intro y
  rcases lt_or_ge (f y) a with hy|hy
  · exact (hf y).congr_of_eventuallyEq (M.unchanged D hf.continuous hy)
  exact (hf y).sub ((M.smooth _ hy).smul ((D.smooth.contMDiff.comp hf) y))

lemma below (y : X) : M.apply D y ≤ f y :=
  sub_le_self _ (mul_nonneg (M.bound y).1 (D.nonneg _))

lemma above (ha : 0 < a) (hy : 0 < f y) : 0 < M.apply D y :=
  (D.safe ha hy).trans_le (sub_le_sub le_rfl (mul_le_of_le_one_left
    (D.nonneg _) (M.bound _).2))

lemma shift_near (hf : Smooth n f) (hh : ∀ᶠ z in 𝓝 x, M.w z = 1) :
    ∀ᶠ z in 𝓝 x, M.apply D z = f z + (r-f x) := by
  filter_upwards [hf.continuous.continuousAt.eventually D.high,hh] with z hz he
  rw [apply,hz,he]
  ring

lemma fixed_near (he : ∀ᶠ z in 𝓝 y, M.w z = 0) :
    M.apply D =ᶠ[𝓝 y] f := by
  filter_upwards [he] with z hz
  simp [apply,hz]

lemma regular [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) (hy : ¬ Critical n f y) :
    ¬ Critical n (M.apply D) y := by
  rcases lt_or_ge (f y) a with h|h
  · apply mt (critical_congr (c := 0) hf (M.apply_smooth D hf) ?_).mp hy
    simp only [add_zero]
    exact M.unchanged D hf.continuous h
  exact (M.down _ h hy).regular (M.bound y) D (M.apply_smooth D hf) (Eventually.of_forall fun _ => rfl)

theorem revalue [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) (ha : 0 < a)
    (hh : ∀ᶠ z in 𝓝 x, M.w z = 1)
    (h₀ : ∀ y, a ≤ f y → Critical n f y → y ≠ x → ∀ᶠ z in 𝓝 y, M.w z = 0)
    (h₁ : ∃ t < 1, ∀ y, t ≤ f y → M.w y = 0) :
    Revalue n f (M.apply D) x r := by
  have he (y : X) (hy : Critical n f y) (hn : y ≠ x) : M.apply D =ᶠ[𝓝 y] f := by
    rcases lt_or_ge (f y) a with h|h
    · exact M.unchanged D hf.continuous h
    exact M.fixed_near D (h₀ _ h hy hn)
  refine ⟨M.apply_smooth D hf,?_,M.shift_near D hf hh,he,fun _ => M.above D ha,
    fun y hy => (M.below D y).trans_lt hy,?_⟩
  · intro y
    by_cases h : y = x
    · subst y
      exact critical_congr hf (M.apply_smooth D hf) (M.shift_near D hf hh)
    by_cases hy : Critical n f y
    · apply critical_congr (c := 0) hf (M.apply_smooth D hf)
      simp only [add_zero]
      exact he y hy h
    exact iff_of_false (M.regular D hf hy) hy
  obtain ⟨t,ht,he⟩ := h₁
  exact ⟨t,ht,fun y hy => by simp [apply,he _ hy]⟩

end Mask
end TwoLink.External.Morse
