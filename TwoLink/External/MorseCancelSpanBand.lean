module

public import TwoLink.External.MorseCancelSpan
public import TwoLink.External.MorseCancelWeight

/-!
# Interpolation in the common regular band of a cancelling pair

Four profiles correspond to the two exterior regions, the overlaps
with only one active cutoff, and the region where both are active.
The displayed order of the interpolation is immaterial at either
end thanks to the affine dependence on the two weights.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Span

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {α d β e x v t δ : ℝ} (S : Span α d β e) (S' : Span (1-β) e (1-α) d)

def central (x v t : ℝ) :=
  mix (S.middle.w t)
    (S.tip (Real.sqrt (t-α+x)*(1-v)))
    (1-S'.tip (Real.sqrt (β-t+v)*(1-x)))

def band (δ x v t : ℝ) :=
  mix (fade δ x)
    (mix (fade δ v) t (1-S'.hill (1-t)))
    (mix (fade δ v) (S.hill t) (S.central S' x v t))

lemma band_left (δ : ℝ) :
    ∀ᶠ t in 𝓝 (α+d), ∀ x v, S.band S' δ x v t =
      mix (fade δ x) t
        (mix (fade δ v) (S.hill t) (S.tip (Real.sqrt (t-α+x)*(1-v)))) := by
  have hh : Tendsto (fun t : ℝ => 1-t) (𝓝 (α+d)) (𝓝 (1-α-d)) := by
    rw [show 1-α-d = 1-(α+d) by ring]
    exact (continuous_const.sub continuous_id).continuousAt
  filter_upwards [S.middle.left _ le_rfl,hh.eventually S'.hill_far] with t hm ht x v
  rw [band,central,hm,mix_left,ht,sub_sub_cancel]
  unfold mix
  ring

lemma band_right (δ : ℝ) :
    ∀ᶠ t in 𝓝 (β-e), ∀ x v, S.band S' δ x v t =
      1-mix (fade δ v) (1-t)
        (mix (fade δ x) (S'.hill (1-t)) (S'.tip (Real.sqrt (β-t+v)*(1-x)))) := by
  filter_upwards [S.middle.right _ le_rfl,S.hill_far] with t hm ht x v
  rw [band,central,hm,mix_right,ht]
  unfold mix
  ring

include S in
lemma positive_left (ht : t ∈ Icc (α+d) (β-e)) (hx : 0 ≤ x) : 0 < t-α+x := by
  linarith [ht.1,S.d_pos]

include S in
lemma positive_right (ht : t ∈ Icc (α+d) (β-e)) (hv : 0 ≤ v) : 0 < β-t+v := by
  linarith [ht.2,S.e_pos]

section Smooth

variable {Y E H : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H Y] {I : ModelWithCorners ℝ E H}
    {X V T : Y → ℝ} {y : Y}

private lemma smooth_sqrt (h : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ T y) (hp : 0 < T y) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => Real.sqrt (T z)) y :=
  (contDiffAt_id.sqrt hp.ne').contMDiffAt.comp _ h

lemma band_smooth (hx : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ X y)
    (hv : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V y) (ht : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ T y)
    (hu : T y ∈ Icc (α+d) (β-e)) (h₁ : 0 ≤ X y) (h₂ : 0 ≤ V y) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => S.band S' δ (X z) (V z) (T z)) y := by
  have hA := (fade_smooth δ).contDiffAt.contMDiffAt.comp _ hx
  have hB := (fade_smooth δ).contDiffAt.contMDiffAt.comp _ hv
  have hL := smooth_sqrt ((ht.sub (contMDiffAt_const (c := α))).add hx)
    (S.positive_left hu h₁)
  have hR := smooth_sqrt (((contMDiffAt_const (c := β)).sub ht).add hv)
    (S.positive_right hu h₂)
  have h₀ : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ => (1:ℝ)) y := contMDiffAt_const
  exact mix_smooth hA (mix_smooth hB ht (h₀.sub
      (S'.hill_smooth.contDiffAt.contMDiffAt.comp _ (h₀.sub ht))))
    (mix_smooth hB (S.hill_smooth.contDiffAt.contMDiffAt.comp _ ht)
      (mix_smooth (S.middle.smooth.contDiffAt.contMDiffAt.comp _ ht)
        (S.tip_smooth.contDiffAt.contMDiffAt.comp _ (hL.smul (h₀.sub hv)))
        (h₀.sub (S'.tip_smooth.contDiffAt.contMDiffAt.comp _ (hR.smul (h₀.sub hx))))))

end Smooth

structure Bounds (α d β e δ x v t : ℝ) : Prop where
  pos : 0 < δ
  small : 16*δ ≤ d
  small' : 16*δ ≤ e
  cap : 4*δ ≤ 1
  first : x ∈ Icc 0 (4*δ)
  second : v ∈ Icc 0 (4*δ)
  time : t ∈ Icc (α+d) (β-e)

namespace Bounds

variable (h : Bounds α d β e δ x v t)
include h

lemma left_sq : (Real.sqrt (t-α+x)*(1-v))^2 ≤ 4*((β+e)-(α-d)) := by
  have ha : 0 ≤ t-α+x := by linarith [h.time.1,h.small,h.first.1,h.pos]
  have hb : (1-v)^2 ≤ 1 := by
    have hx : 0 ≤ 1-v := by linarith [h.second.2,h.cap]
    nlinarith [h.second.1]
  rw [mul_pow,Real.sq_sqrt ha]
  exact (mul_le_of_le_one_right ha hb).trans
    (by linarith [h.time.1,h.time.2,h.small,h.small',h.pos,h.first.2])

lemma right_sq : (Real.sqrt (β-t+v)*(1-x))^2 ≤ 4*((1-α+d)-(1-β-e)) := by
  have ha : 0 ≤ β-t+v := by linarith [h.time.2,h.small',h.second.1,h.pos]
  have hb : (1-x)^2 ≤ 1 := by
    have hx : 0 ≤ 1-x := by linarith [h.first.2,h.cap]
    nlinarith [h.first.1]
  rw [mul_pow,Real.sq_sqrt ha]
  exact (mul_le_of_le_one_right ha hb).trans
    (by linarith [h.time.1,h.time.2,h.small,h.small',h.pos,h.second.2])

end Bounds


lemma tips (h : Bounds α d β e δ x v t) :
    1-S'.hill (1-t) ≤ 1-S'.tip (Real.sqrt (β-t+v)*(1-x)) ∧
    1-S'.tip (Real.sqrt (β-t+v)*(1-x)) ≤ S.tip (Real.sqrt (t-α+x)*(1-v)) ∧
    S.tip (Real.sqrt (t-α+x)*(1-v)) ≤ S.hill t := by
  obtain ⟨hl,hu⟩ := S.tip_range h.left_sq
  obtain ⟨hl',hu'⟩ := S'.tip_range h.right_sq
  have ha := S.hill_range (show t ∈ Icc (α-d) (β-e) from
    ⟨S.ua.le.trans h.time.1,h.time.2⟩)
  have hb := S'.hill_range (show 1-t ∈ Icc (1-β-e) (1-α-d) by
    constructor <;> linarith [h.time.1,h.time.2,S.e_pos])
  exact ⟨by linarith [hb.1],by linarith [S.mirror_p S',S.gap],hu.trans ha.1⟩

lemma central_bound (h : Bounds α d β e δ x v t) :
    S.central S' x v t ∈ Icc (1-S'.hill (1-t)) (S.hill t) := by
  obtain ⟨hl,hm,hu⟩ := S.tips S' h
  exact mix_range (S.middle.bound _) ⟨hl.trans hm,hu⟩ ⟨hl,hm.trans hu⟩

lemma upper_order (ht : t ∈ Icc (α+d) (β-e)) :
    S.hill t ∈ Icc t (β-e) := by
  have h : t ∈ Icc (α-d) (β-e) := ⟨S.ua.le.trans ht.1,ht.2⟩
  exact ⟨S.hill_above h,(S.hill_range h).2⟩

include S' in
lemma lower_order (ht : t ∈ Icc (α+d) (β-e)) :
    1-S'.hill (1-t) ∈ Icc (α+d) t := by
  have h : 1-t ∈ Icc (1-β-e) (1-α-d) := by
    constructor <;> linarith [ht.1,ht.2,S'.d_pos]
  exact ⟨by linarith [(S'.hill_range h).2],by linarith [S'.hill_above h]⟩

lemma band_range (hδ : 0 < δ) (hd : 16*δ ≤ d) (he : 16*δ ≤ e)
    (hsmall : 4*δ ≤ 1) (hx : x ∈ Icc 0 (4*δ)) (hv : v ∈ Icc 0 (4*δ))
    (ht : t ∈ Icc (α+d) (β-e)) :
    S.band S' δ x v t ∈ Icc (α-d) (β+e) := by
  have h : Bounds α d β e δ x v t := ⟨hδ,hd,he,hsmall,hx,hv,ht⟩
  have hl := S'.lower_order ht
  have hu := S.upper_order ht
  have hm := S.central_bound S' h
  apply Icc_subset_Icc S.ua.le S.bv.le
  exact mix_range (fade_bound _ _)
    (mix_range (fade_bound _ _) ht ⟨hl.1,hl.2.trans ht.2⟩)
    (mix_range (fade_bound _ _) ⟨ht.1.trans hu.1,hu.2⟩
      ⟨hl.1.trans hm.1,hm.2.trans hu.2⟩)

end TwoLink.External.Morse.Cancellation.Span
