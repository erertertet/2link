module

public import TwoLink.External.MorseOrderChange
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotone changes of the height in a chart

A scalar cutoff raises a maximum or lowers a minimum by an arbitrary
amount. Its derivative is at least one throughout the transition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

open Real

lemma critical_scalar [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) (hg : Smooth n g)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hp : deriv u (f x) ≠ 0)
    (he : g =ᶠ[𝓝 x] u ∘ f) : Critical n g x ↔ Critical n f x := by
  have hx := mem_chart_source (E n) x
  have hv := (chart n x).left_inv hx
  have h : ∀ᶠ z in 𝓝 x, g z = (u ∘ f) z + 0 := by simp only [add_zero]; exact he
  rw [critical_iff hg hx,critical_iff hf hx,(gradient_congr hx h).self_of_nhds]
  have ha := (local_smooth hf ((chart n x).map_source hx)).differentiableAt (by simp)
  have hb := (hu.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt_of_eq
    (chart n x x) ha.hasFDerivAt (by rw [comp_apply,hv])
  change fderiv ℝ (u ∘ (f ∘ _)) _ = 0 ↔ fderiv ℝ (f ∘ _) _ = 0
  rw [hb.fderiv,smul_eq_zero]
  exact or_iff_right hp

namespace Extreme

variable {c d δ : ℝ}

def tune (c δ d t : ℝ) := t + δ * (1-smoothTransition ((δ*(c-t)-d)/d))

lemma smooth (c δ d : ℝ) : ContDiff ℝ ∞ (tune c δ d) :=
  contDiff_id.add (contDiff_const.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp (((contDiff_const.mul
      (contDiff_const.sub contDiff_id)).sub contDiff_const).div_const _))))

lemma pos (c δ : ℝ) (hd : 0 < d) (t : ℝ) : 0 < deriv (tune c δ d) t := by
  have ha : HasDerivAt (fun z => (δ*(c-z)-d)/d) (-δ/d) t := by
    convert! ((((hasDerivAt_id' t).const_sub c).const_mul δ).sub_const d).div_const d using 1
    ring
  have ht := ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t ha
  have hh := (hasDerivAt_id' t).add ((ht.const_sub 1).const_mul δ)
  rw [show deriv (tune c δ d) t = _ from hh.deriv]
  have hn : 0 ≤ deriv smoothTransition ((δ*(c-t)-d)/d) := smoothTransition.monotone.deriv_nonneg
  have h : 0 ≤ deriv smoothTransition ((δ*(c-t)-d)/d) * δ^2 / d := by positivity
  convert! add_pos_of_pos_of_nonneg one_pos h using 1
  ring

lemma near (hd : 0 < d) (c δ : ℝ) : ∀ᶠ t in 𝓝 c, tune c δ d t = t + δ := by
  have hc : Continuous (fun t => δ*(c-t)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hd : δ*(c-c) < d))]
    with t ht
  have he := smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ht)) hd.le)
  simp only [tune,he,sub_zero,mul_one]

lemma far {t : ℝ} (hd : 0 < d) (ht : 2*d ≤ δ*(c-t)) : tune c δ d t = t := by
  have he : smoothTransition ((δ*(c-t)-d)/d) = 1 :=
    smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  simp [tune,he]

lemma between {t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1) (hr : 0 < c+δ)
    (hr' : c+δ < 1) (h : 0 ≤ δ*(c-t)) : tune c δ d t ∈ Ioo 0 1 := by
  have hm := (strictMono_of_deriv_pos (pos c δ hd)).monotone
  have he := (near hd c δ).self_of_nhds
  have hh : 0 ≤ 1 - smoothTransition ((δ*(c-t)-d)/d) := sub_nonneg.mpr (smoothTransition.le_one _)
  rcases lt_trichotomy δ 0 with hn|hn|hn
  · have hc : c ≤ t := by nlinarith
    exact ⟨hr.trans_le (he.symm.trans_le (hm hc)),
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn.le hh)).trans_lt ht'⟩
  · simp [tune,hn,ht,ht']
  have hc : t ≤ c := by nlinarith
  exact ⟨ht.trans_le (le_add_of_nonneg_right (mul_nonneg hn.le hh)),
    (hm hc).trans_lt (he.trans_lt hr')⟩

end Extreme
end TwoLink.External.Morse
