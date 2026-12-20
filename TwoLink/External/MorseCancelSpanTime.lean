module

public import TwoLink.External.MorseCancelSpanBand

/-!
# The time derivative at the axes and outside the active strips

At the common axis both tip profiles decrease in time, and the
middle ramp interpolates toward the lower of the two. If either
strip is inactive, the remaining two profiles both increase.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Span

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {α d β e x v t δ : ℝ} (S : Span α d β e) (S' : Span (1-β) e (1-α) d)

lemma mix_fixed {f g : ℝ → ℝ} {u v t : ℝ} (w : ℝ)
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => mix w (f s) (g s)) (mix w u v) t := by
  simpa only [zero_mul,add_zero] using mix_deriv (hasDerivAt_const t w) hf hg

lemma central_time (h : Bounds α d β e δ 0 0 t) :
    ∃ j < 0, HasDerivAt (S.central S' 0 0) j t := by
  have h₁ : 0 < t-α := by linarith [h.time.1,S.d_pos]
  have h₂ : 0 < β-t := by linarith [h.time.2,S.e_pos]
  have ha := (S.tip_deriv _).comp t (((hasDerivAt_id' t).sub_const α).sqrt h₁.ne')
  have hb := ((S'.tip_deriv _).comp t (((hasDerivAt_id' t).const_sub β).sqrt h₂.ne')).const_sub 1
  have hp := Real.sqrt_pos.mpr h₁
  have hq := Real.sqrt_pos.mpr h₂
  have hl : -S.k * (1 / (2 * Real.sqrt (t-α))) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos S.k_pos) (by positivity)
  have hr : -(-S'.k * (-1 / (2 * Real.sqrt (β-t)))) < 0 :=
    neg_neg_of_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos S'.k_pos)
      (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hm := (S.tips S' h).2.1
  simp only [add_zero,sub_zero,mul_one] at hm
  have he := mix_deriv (S.middle.hd t) ha hb
  simp only [comp_apply] at he
  have hh := add_neg_of_neg_of_nonpos (mix_neg (S.middle.bound t) hl hr)
    (mul_nonpos_of_nonneg_of_nonpos (S.middle.mono.deriv_nonneg (x := t)) (sub_nonpos.mpr hm))
  refine ⟨_,hh,?_⟩
  unfold central
  simpa only [add_zero,sub_zero,mul_one] using he

theorem band_time (hδ : 0 < δ) (hd : 16*δ ≤ d) (he : 16*δ ≤ e)
    (hsmall : 4*δ ≤ 1) (hx : x ∈ Icc 0 (4*δ)) (hv : v ∈ Icc 0 (4*δ))
    (ht : t ∈ Icc (α+d) (β-e))
    (h : (x = 0 ∧ v = 0) ∨ fade δ x = 0 ∨ fade δ v = 0) :
    ∃ j ≠ 0, HasDerivAt (S.band S' δ x v) j t := by
  rcases h with ⟨rfl,rfl⟩ | ha | hb
  · obtain ⟨j,hj,hh⟩ := S.central_time S' (δ := δ) ⟨hδ,hd,he,hsmall,hx,hv,ht⟩
    have h : S.band S' δ 0 0 = S.central S' 0 0 := by
      ext s
      rw [band,fade_small hδ hδ.le,mix_right,mix_right]
    rw [h]
    exact ⟨j,hj.ne,hh⟩
  · obtain ⟨j,hj,hh⟩ := S'.hill_slope (1-t)
    have h := (hh.comp t ((hasDerivAt_id' t).const_sub 1)).const_sub 1
    have he' : S.band S' δ x v = fun s => mix (fade δ v) s (1-S'.hill (1-s)) := by
      ext s
      rw [band,ha,mix_left]
    rw [he']
    exact ⟨_,(mix_pos (fade_bound _ _) zero_lt_one
      (show 0 < -(j * -1) by linarith)).ne',mix_fixed _ (hasDerivAt_id' _) h⟩
  obtain ⟨j,hj,hh⟩ := S.hill_slope t
  have he' : S.band S' δ x v = fun s => mix (fade δ x) s (S.hill s) := by
    ext s
    rw [band,hb,mix_left,mix_left]
  rw [he']
  exact ⟨_,(mix_pos (fade_bound _ _) zero_lt_one hj).ne',mix_fixed _ (hasDerivAt_id' _) hh⟩

end TwoLink.External.Morse.Cancellation.Span
