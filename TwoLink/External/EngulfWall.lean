module

public import TwoLink.External.EngulfScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth movement toward cell centers

The floor function chooses a center in each unit interval. At an integer,
the transition factor vanishes on a neighborhood, so this discontinuous
choice still gives a smooth displacement.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Filter Topology Real
open scoped ContDiff

def wall (x : ℝ) : ℝ := 1 - cos (x * (2 * π))

def middle (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + 1/2

def gate (x σ : ℝ) : ℝ := smoothTransition (2 * (wall x * σ) - 1)

def drift (x σ : ℝ) : ℝ := (middle x - x) * gate x σ

lemma wall_nonneg (x : ℝ) : 0 ≤ wall x := sub_nonneg.mpr (cos_le_one _)

lemma wall_zero (x : ℝ) : wall x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [wall,sub_eq_zero,eq_comm,cos_eq_one_iff]
  exact exists_congr (fun i => mul_left_inj' (by positivity : (2:ℝ) * π ≠ 0))

lemma wall_smooth : ContDiff ℝ ∞ wall :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))

lemma wall_deriv (x : ℝ) :
    deriv wall x = sin (x * (2 * π)) * (2 * π) := by
  have h := ((hasDerivAt_cos _).comp x ((hasDerivAt_id' x).mul_const (2 * π))).const_sub 1
  convert h.deriv using 1
  · rfl
  · ring

lemma wall_sign (x : ℝ) : 0 ≤ deriv wall x * (middle x - x) := by
  rw [wall_deriv]
  have hf := Int.floor_le x
  have hg := Int.lt_floor_add_one x
  rcases le_total x (middle x) with h | h
  · refine mul_nonneg (mul_nonneg ?_ (by positivity)) (sub_nonneg.mpr h)
    rw [← sin_sub_int_mul_two_pi _ ⌊x⌋]
    unfold middle at h
    exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      (sub_nonpos.mpr h)
    rw [← sin_sub_int_mul_two_pi _ (⌊x⌋ + 1)]
    push_cast
    unfold middle at h
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma drift_le (x σ : ℝ) : |drift x σ| ≤ 1 := by
  rw [drift,abs_mul,abs_of_nonneg (show 0 ≤ gate x σ from smoothTransition.nonneg _)]
  have hm : |middle x - x| ≤ 1 := by
    unfold middle
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  exact (mul_le_mul_of_nonneg_right hm (smoothTransition.nonneg _)).trans
    ((one_mul _).le.trans (smoothTransition.le_one _))

lemma drift_gate (x σ : ℝ) (h : 1 ≤ wall x * σ) : x + drift x σ = middle x := by
  rw [drift,gate,smoothTransition.one_of_one_le (by linarith),mul_one,add_sub_cancel]

lemma drift_germ {X : Type} [TopologicalSpace X] {p : X} {f g : X → ℝ}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    (fun x => drift (f x) (g x)) =ᶠ[𝓝 p]
      (fun x => (middle (f p) - f x) * gate (f x) (g x)) := by
  by_cases h : wall (f p) = 0
  · have hc : ContinuousAt (fun x => 2 * (wall (f x) * g x) - 1) p :=
      (continuousAt_const.mul ((wall_smooth.continuous.continuousAt.comp hf).mul hg)).sub
        continuousAt_const
    have hn : 2 * (wall (f p) * g p) - 1 < 0 := by rw [h]; norm_num
    filter_upwards [hc.eventually (gt_mem_nhds hn)] with x hx
    have hz : gate (f x) (g x) = 0 := smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [drift,hz,mul_zero,mul_zero]
  · have hl : (⌊f p⌋ : ℝ) < f p :=
      (Int.floor_le _).lt_of_ne (fun e => h ((wall_zero _).mpr ⟨_,e⟩))
    filter_upwards [hf.eventually (Ioo_mem_nhds hl (Int.lt_floor_add_one _))] with x hx
    have he : middle (f x) = middle (f p) := by
      unfold middle
      rw [Int.floor_eq_iff.mpr ⟨hx.1.le,hx.2⟩]
    rw [drift,he]

lemma drift_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X} {f g : X → ℝ} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => drift (f x) (g x)) p := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (drift_germ hf.continuousAt hg.continuousAt)
  exact (contDiffAt_const.sub hf).mul
    (smoothTransition.contDiffAt.comp p
      ((contDiffAt_const.mul ((wall_smooth.contDiffAt.comp p hf).mul hg)).sub contDiffAt_const))

def factor (x σ : ℝ) : ℝ :=
  (middle x - x) * deriv smoothTransition (2 * (wall x * σ) - 1) * 2

lemma factor_sign (x σ : ℝ) : 0 ≤ deriv wall x * factor x σ := by
  rw [factor,← mul_assoc,← mul_assoc]
  exact mul_nonneg (mul_nonneg (wall_sign x) smoothTransition.monotone.deriv_nonneg)
    (by norm_num)

lemma drift_deriv {x : ℝ} {f g : ℝ → ℝ} {v w : ℝ}
    (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) :
    HasDerivAt (fun t => drift (f t) (g t))
      (-v * gate (f x) (g x) + factor (f x) (g x) *
       (g x * (deriv wall (f x) * v) + wall (f x) * w)) x := by
  have hu : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hw := ((wall_smooth.differentiable (by simp) _).hasDerivAt.comp x hf).mul hg
  have hd := (hu.differentiable (by simp) _).hasDerivAt.comp x
    ((hw.const_mul 2).sub_const 1)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (drift_germ hf.continuousAt hg.continuousAt)
  convert (hf.const_sub (middle (f x))).mul hd using 1
  · rfl
  simp only [Function.comp_apply,Pi.mul_apply,gate,factor]
  ring

end TwoLink.External.Engulf.Grid
