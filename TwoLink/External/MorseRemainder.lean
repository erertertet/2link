module

public import TwoLink.External.MorseTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local representation by a smooth family of quadratic forms
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Taylor

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → ℝ} {a x : V}

lemma integral_app {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {g : ℝ → A →L[ℝ] B} (hg : ContinuousOn g (Icc (0:ℝ) 1)) (u : A) :
    (∫ t in Icc (0:ℝ) 1, g t) u = ∫ t in Icc (0:ℝ) 1, g t u :=
  ContinuousLinearMap.integral_apply (hg.integrableOn_Icc (μ := volume)) u

lemma remainder_diag (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (a + t • x))
    (hc : fderiv ℝ f a = 0) : remainder f a x x x = f (a+x) - f a := by
  have h₁ : ContinuousOn (weight f a x) (Icc (0:ℝ) 1) := by
    intro t ht
    have hs : ContinuousAt (fun s : ℝ => (x,s)) t := continuousAt_const.prodMk_nhds continuousAt_id
    exact ((weight_smooth (hf t ht)).continuousAt.comp (f := (fun s : ℝ => (x,s))) hs).continuousWithinAt
  have h₂ := h₁.clm_apply (continuousOn_const (c := x))
  have h₃ := h₂.clm_apply (continuousOn_const (c := x))
  unfold remainder
  rw [integral_app h₁,
    integral_app h₂,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => weight f a x t x x)
    (a := (0:ℝ)) (b := 1) (fun t ht => segment_deriv (hf t (by
      simpa only [uIcc_of_le zero_le_one] using ht)))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
  simpa [hc] using hd

omit [FiniteDimensional ℝ V] in
lemma remainder_smooth {U : Set V} (hu : IsOpen U)
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (a + t • x)) :
    ContDiffOn ℝ ∞ (remainder f a) U := by
  apply ContDiffOn.parametric_integral (f := weight f a) hu isCompact_Icc
    (Subset.rfl : Icc (0:ℝ) 1 ⊆ _) _ measure_Icc_lt_top.ne
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  exact (weight_smooth (hf x hx t ht)).contDiffWithinAt

lemma expansion (hf : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ f y) (hc : fderiv ℝ f a = 0) :
    ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ (remainder f a) x ∧
      remainder f a x x x = f (a+x) - f a := by
  have hs : ∀ᶠ x in 𝓝 (0 : V), ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (a + t • x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hd : Continuous (fun q : V × ℝ => a + q.2 • q.1) := by fun_prop
    have ht : Tendsto (fun q : V × ℝ => a + q.2 • q.1) (𝓝 (0,t)) (𝓝 a) := by
      simpa using hd.continuousAt (x := (0,t)) |>.tendsto
    exact ht.eventually hf
  obtain ⟨U,hu,ho,h₀⟩ := _root_.mem_nhds_iff.mp hs
  filter_upwards [ho.mem_nhds h₀] with x hx
  exact ⟨(remainder_smooth ho (fun _ hy => hu hy)).contDiffAt (ho.mem_nhds hx),
    remainder_diag (hu hx) hc⟩

end TwoLink.External.Morse.Taylor
