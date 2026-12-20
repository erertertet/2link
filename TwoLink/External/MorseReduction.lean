module

public import TwoLink.External.MorseRemainder

/-!
# The local Morse lemma before choosing the signs of the coordinates

The local change fixes zero and reduces the Taylor remainder to
half the Hessian of the function at the critical point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology
open Function Set Filter Metric

variable {n : ℕ} {f : E n → ℝ} {a : E n}

lemma perfect_form (hs : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ f y)
    (hn : Surjective (Taylor.hessian f a)) :
    ∃ B : E n ≃L[ℝ] Dual n, Taylor.remainder f a 0 = B.toContinuousLinearMap ∧
      ∀ u v, B u v = B v u := by
  have hh : Surjective (Taylor.remainder f a 0) := by
    rw [Taylor.remainder_zero]
    intro y
    obtain ⟨u,hu⟩ := hn ((2:ℝ) • y)
    refine ⟨u,?_⟩
    change (1/2:ℝ) • Taylor.hessian f a u = y
    rw [hu,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  obtain ⟨B,hB⟩ := Sard.invertible_of_surjective (dim_dual n) hh
  refine ⟨B,hB.symm,fun u v => ?_⟩
  change B.toContinuousLinearMap u v = B.toContinuousLinearMap v u
  rw [hB,Taylor.remainder_zero]
  change (1/2:ℝ) * Taylor.hessian f a u v = (1/2:ℝ) * Taylor.hessian f a v u
  exact congrArg _ (hs.self_of_nhds.isSymmSndFDerivAt (by simp) u v)

theorem reduction (hs : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ f y)
    (hc : fderiv ℝ f a = 0) (hn : Surjective (Taylor.hessian f a)) :
    ∃ (B : E n ≃L[ℝ] Dual n) (e : OpenPartialHomeomorph (E n) (E n)),
      (∀ u v, B u v = B v u) ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ᶠ x in 𝓝 (0 : E n), f (a+x) = f a + B (e x) (e x) := by
  obtain ⟨B,hB,hb⟩ := perfect_form hs hn
  have h := Taylor.expansion hs hc
  obtain ⟨e,he,he₀,hd,hi,hq⟩ := Square.reduce B hb hB (h.mono fun _ hx => hx.1)
  refine ⟨B,e,hb,he,he₀,hd,hi,?_⟩
  filter_upwards [h,e.open_source.mem_nhds he] with x hx hu
  rw [← hq x hu,hx.2,add_sub_cancel]

end TwoLink.External.Morse
