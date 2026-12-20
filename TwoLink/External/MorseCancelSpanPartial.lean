module

public import TwoLink.External.MorseCancelSpanTime

/-!
# Spatial derivatives of the interpolation across the crossing

In the overlap each profile varies in the required direction.
The change of cutoff contributes a term of the same weak sign.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Span

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {α d β e x v t δ : ℝ} (S : Span α d β e) (S' : Span (1-β) e (1-α) d)

lemma central_x (h : Bounds α d β e δ x v t) (hB : 0 < fade δ v) :
    ∃ j < 0, HasDerivAt (fun s => S.central S' s v t) j x := by
  have hv : 0 < 1-v := by linarith [fade_active h.pos hB,h.cap]
  have hl := S.positive_left h.time h.first.1
  have hr := S.positive_right h.time h.second.1
  have ha := (S.tip_deriv _).comp x
    ((((hasDerivAt_id' x).const_add (t-α)).sqrt hl.ne').mul_const (1-v))
  have hb := ((S'.tip_deriv _).comp x
    (((hasDerivAt_id' x).const_sub 1).const_mul (Real.sqrt (β-t+v)))).const_sub 1
  refine ⟨_,?_,mix_fixed (S.middle.w t) ha hb⟩
  exact mix_neg (S.middle.bound _)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos S.k_pos) (by positivity))
    (neg_neg_of_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos S'.k_pos)
      (mul_neg_of_pos_of_neg (by positivity) (by norm_num))))

lemma central_v (h : Bounds α d β e δ x v t) (hA : 0 < fade δ x) :
    ∃ j > 0, HasDerivAt (fun s => S.central S' x s t) j v := by
  have hx : 0 < 1-x := by linarith [fade_active h.pos hA,h.cap]
  have hl := S.positive_left h.time h.first.1
  have hr := S.positive_right h.time h.second.1
  have ha := (S.tip_deriv _).comp v
    (((hasDerivAt_id' v).const_sub 1).const_mul (Real.sqrt (t-α+x)))
  have hb := ((S'.tip_deriv _).comp v
    ((((hasDerivAt_id' v).const_add (β-t)).sqrt hr.ne').mul_const (1-x))).const_sub 1
  refine ⟨_,?_,mix_fixed (S.middle.w t) ha hb⟩
  exact mix_pos (S.middle.bound _)
    (mul_pos_of_neg_of_neg (neg_neg_of_pos S.k_pos)
      (mul_neg_of_pos_of_neg (by positivity) (by norm_num)))
    (neg_pos.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos S'.k_pos) (by positivity)))

private lemma mix_le {s u w u' w' : ℝ} (hs : s ∈ Icc 0 1)
    (hu : u ≤ u') (hw : w ≤ w') : mix s u w ≤ mix s u' w' :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left hw hs.1)

private lemma mix_zero (s y : ℝ) : mix s 0 y = s*y := by simp [mix]

theorem band_x (hδ : 0 < δ) (hd : 16*δ ≤ d) (he : 16*δ ≤ e)
    (hsmall : 4*δ ≤ 1) (hx : x ∈ Icc 0 (4*δ)) (hv : v ∈ Icc 0 (4*δ))
    (ht : t ∈ Icc (α+d) (β-e)) (hA : 0 < fade δ x) (hB : 0 < fade δ v) :
    ∃ j ≠ 0, HasDerivAt (fun s => S.band S' δ s v t) j x := by
  have h : Bounds α d β e δ x v t := ⟨hδ,hd,he,hsmall,hx,hv,ht⟩
  obtain ⟨j,hj,hh⟩ := S.central_x S' h hB
  obtain ⟨r,hr,hr'⟩ := fade_deriv hδ x
  have hu := mix_fixed (fade δ v) (hasDerivAt_const x (S.hill t)) hh
  have he' := mix_deriv hr' (hasDerivAt_const x (mix (fade δ v) t (1-S'.hill (1-t)))) hu
  refine ⟨_,ne_of_lt ?_,he'⟩
  rw [mix_zero,mix_zero]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hA (mul_neg_of_pos_of_neg hB hj))
    (mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr
      (mix_le (fade_bound _ _) (S.upper_order ht).1 (S.central_bound S' h).1)))

theorem band_v (hδ : 0 < δ) (hd : 16*δ ≤ d) (he : 16*δ ≤ e)
    (hsmall : 4*δ ≤ 1) (hx : x ∈ Icc 0 (4*δ)) (hv : v ∈ Icc 0 (4*δ))
    (ht : t ∈ Icc (α+d) (β-e)) (hA : 0 < fade δ x) (hB : 0 < fade δ v) :
    ∃ j ≠ 0, HasDerivAt (fun s => S.band S' δ x s t) j v := by
  have h : Bounds α d β e δ x v t := ⟨hδ,hd,he,hsmall,hx,hv,ht⟩
  obtain ⟨j,hj,hh⟩ := S.central_v S' h hA
  obtain ⟨r,hr,hr'⟩ := fade_deriv hδ v
  have hl := mix_deriv hr' (hasDerivAt_const v t) (hasDerivAt_const v (1-S'.hill (1-t)))
  have hu := mix_deriv hr' (hasDerivAt_const v (S.hill t)) hh
  refine ⟨_,ne_of_gt ?_,mix_fixed (fade δ x) hl hu⟩
  rw [mix_zero,mix_zero,mul_zero,zero_add]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (fade_bound _ _).2)
      (mul_nonneg_of_nonpos_of_nonpos hr (sub_nonpos.mpr (S'.lower_order ht).2)))
    (mul_pos hA (add_pos_of_pos_of_nonneg (mul_pos hB hj)
      (mul_nonneg_of_nonpos_of_nonpos hr (sub_nonpos.mpr (S.central_bound S' h).2))))

end TwoLink.External.Morse.Cancellation.Span
