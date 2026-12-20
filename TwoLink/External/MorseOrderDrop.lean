module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A scalar height drop with derivative strictly less than one

Integrate a plateau of height one, then scale the integral so that it
has exactly the desired total increase. The drop vanishes below the
bottom level and is constant near the upper critical value.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology
open Real Set Filter MeasureTheory

structure Drop (a r c : ℝ) where
  D : ℝ → ℝ
  smooth : ContDiff ℝ ∞ D
  low : ∀ t, t ≤ a → D t = 0
  high : ∀ᶠ t in 𝓝 c, D t = c-r
  bound : ∀ t, deriv D t ∈ Ico 0 1

namespace Drop

variable {a r c : ℝ}

private lemma mass {f w : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (w t) t)
    {s t k : ℝ} (h : s ≤ t) (hw : ∀ z ∈ Ioo s t, w z = k) :
    f t - f s = k*(t-s) := by
  rcases h.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨z,hz,h'⟩ := exists_hasDerivAt_eq_slope f w hl
    (show Continuous f from continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn (fun t _ => hf t)
  rw [hw _ hz] at h'
  exact ((eq_div_iff (sub_pos.mpr hl).ne').mp h').symm

theorem exists_drop (ha : a < r) (hr : r < c) : Nonempty (Drop a r c) := by
  let d := (r-a)/4
  have hd : 0 < d := by dsimp [d]; linarith
  let w (t : ℝ) := smoothTransition ((t-a)/d) * smoothTransition ((c-d-t)/d)
  have hs : ContDiff ℝ ∞ w :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hw (t : ℝ) : w t ∈ Icc 0 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
        (smoothTransition.le_one _)⟩
  let f (t : ℝ) := ∫ z in a..t, w z
  have hf (t : ℝ) : HasDerivAt f (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable a t)
      hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have hfd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hsm : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨hfd,(show deriv f = w from funext fun t =>
      (hf t).deriv).symm ▸ hs⟩
  have hm := monotone_of_deriv_nonneg hfd fun t => ((hf t).deriv.symm ▸ (hw t).1)
  have hz : f a = 0 := by simp [f]
  have hh : a+d ≤ c-2*d := by dsimp [d]; linarith
  have hM := mass hf (k := 1) hh (fun z hz => by
    have h₁ := smoothTransition.one_of_one_le
      (show 1 ≤ (z-a)/d from (le_div_iff₀ hd).mpr (by linarith [hz.1]))
    have h₂ := smoothTransition.one_of_one_le
      (show 1 ≤ (c-d-z)/d from (le_div_iff₀ hd).mpr (by linarith [hz.2]))
    simp [w,h₁,h₂])
  have hl : c-r < f c := by
    have h₁ := hm (show a ≤ a+d by linarith)
    have h₂ := hm (show c-2*d ≤ c by linarith)
    dsimp [d] at hM h₁ h₂
    linarith
  have hp := (sub_pos.mpr hr).trans hl
  let k := (c-r)/f c
  have hk : 0 < k := div_pos (sub_pos.mpr hr) hp
  have hk' : k < 1 := (div_lt_one hp).mpr hl
  have flat (t : ℝ) (ht : c-d ≤ t) : f t = f (c-d) := by
    have hm' := mass hf (k := 0) ht (fun z hz => by
      have hh' := smoothTransition.zero_of_nonpos (show (c-d-z)/d ≤ 0 from
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.1.le) hd.le)
      simp [w,hh'])
    linarith
  refine ⟨⟨fun t => k*f t,contDiff_const.mul hsm,?_,?_,?_⟩⟩
  · intro t ht
    have hm' := mass hf (k := 0) ht (fun z hz => by
      have hh' := smoothTransition.zero_of_nonpos (show (z-a)/d ≤ 0 from
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2.le) hd.le)
      simp [w,hh'])
    rw [show f t = 0 by linarith,mul_zero]
  · have h₀ : c-d < c := by linarith
    filter_upwards [lt_mem_nhds h₀] with t ht
    rw [flat t (le_of_lt ht),← flat c h₀.le]
    exact div_mul_cancel₀ _ hp.ne'
  intro t
  rw [((hf t).const_mul k).deriv]
  exact ⟨mul_nonneg hk.le (hw t).1,
    (mul_le_of_le_one_right hk.le (hw t).2).trans_lt hk'⟩

variable (D : Drop a r c)

lemma monotone : Monotone D.D := monotone_of_deriv_nonneg (D.smooth.differentiable (by simp))
  (fun t => (D.bound t).1)

lemma nonneg (t : ℝ) : 0 ≤ D.D t := by
  rcases le_total t a with h|h
  · exact (D.low t h).ge
  exact (D.low _ le_rfl).symm.trans_le (D.monotone h)

lemma strict : StrictMono (fun t => t-D.D t) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [show deriv (fun s => s-D.D s) t = 1-deriv D.D t from
    ((hasDerivAt_id' t).sub (D.smooth.differentiable (by simp) t).hasDerivAt).deriv]
  exact sub_pos.mpr (D.bound t).2

lemma safe (ha : 0 < a) {t : ℝ} (ht : 0 < t) : 0 < t-D.D t := by
  have h := D.strict ht
  simpa only [D.low _ ha.le,sub_zero] using h

end Drop
end TwoLink.External.Morse
