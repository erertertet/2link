module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-!
# Bounded smooth reparametrizations which fix a neighborhood of zero

Smoothly interpolate from the identity to twice the radial compression.
On the transition band the extra derivative term has nonnegative sign.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Shrink

open Set Filter Real
open scoped ContDiff Topology

def cap (t : ℝ) := 2*t / √(1+t^2)
def weight (t : ℝ) := smoothTransition (t^2 - 1)
def blend (t : ℝ) := t + weight t * (cap t - t)

lemma root_pos (t : ℝ) : 0 < √(1+t^2) := by positivity

lemma cap_bound (t : ℝ) : |cap t| < 2 := by
  rw [cap,abs_div,abs_of_pos (root_pos t),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_lt_iff₀ (root_pos t)]
  exact mul_lt_mul_of_pos_left
    ((Real.lt_sqrt (abs_nonneg t)).mpr (by rw [sq_abs]; linarith)) (by norm_num)

lemma cap_smooth : ContDiff ℝ ∞ cap :=
  (contDiff_const.mul contDiff_id).div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro t; change (1:ℝ)+t^2 ≠ 0; positivity))
    (fun t => (root_pos t).ne')

lemma cap_deriv (t : ℝ) : HasDerivAt cap (2 / √(1+t^2)^3) t := by
  have hr : HasDerivAt (fun x : ℝ => 1+x^2) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add 1
  have hs : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have h : (0 : ℝ) < 1+t^2 := by positivity
  convert hs.div (hr.sqrt h.ne') (root_pos t).ne' using 1
  · rfl
  have := root_pos t
  have he := Real.sq_sqrt h.le
  field_simp
  nlinarith

lemma weight_smooth : ContDiff ℝ ∞ weight :=
  smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

lemma weight_deriv (t : ℝ) : HasDerivAt weight
    (deriv smoothTransition (t^2-1) * (2*t)) t := by
  have hs : HasDerivAt (fun x : ℝ => x^2-1) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).sub_const 1
  exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t hs

theorem blend_smooth : ContDiff ℝ ∞ blend :=
  contDiff_id.add (weight_smooth.mul (cap_smooth.sub contDiff_id))

lemma blend_near {t : ℝ} (ht : |t| ≤ 1) : blend t = t := by
  have hw : weight t = 0 :=
    smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t,abs_nonneg t])
  rw [blend,hw,zero_mul,add_zero]

lemma blend_far {t : ℝ} (ht : 2 ≤ t^2) : blend t = cap t := by
  have hw : weight t = 1 := smoothTransition.one_of_one_le (by linarith)
  rw [blend,hw,one_mul,add_sub_cancel]

theorem blend_bound (t : ℝ) : |blend t| < 2 := by
  rcases le_or_gt 2 (t^2) with ht | ht
  · rw [blend_far ht]
    exact cap_bound t
  have hb : |t| < 2 := by nlinarith [sq_abs t]
  have hw : 0 ≤ weight t := smoothTransition.nonneg _
  have hu : weight t ≤ 1 := smoothTransition.le_one _
  have hc := cap_bound t
  rw [abs_lt] at hb hc ⊢
  unfold blend
  rcases le_total (cap t) t with h|h <;> constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h hw]

lemma extra_nonneg {t : ℝ} (h : t^2 ≤ 2) :
    0 ≤ deriv smoothTransition (t^2-1) * (2*t) * (cap t - t) := by
  have ha : √(1+t^2) ≤ 2 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have hb : 0 ≤ 2 / √(1+t^2) - 1 :=
    sub_nonneg.mpr ((one_le_div (root_pos t)).mpr ha)
  have hd : 0 ≤ deriv smoothTransition (t^2-1) := smoothTransition.monotone.deriv_nonneg
  rw [show deriv smoothTransition (t^2-1) * (2*t) * (cap t - t) =
    2 * deriv smoothTransition (t^2-1) * t^2 * (2 / √(1+t^2) - 1) by unfold cap; ring]
  positivity

theorem blend_deriv (t : ℝ) : 0 < deriv blend t := by
  have hp : 0 < 2 / √(1+t^2)^3 := by positivity
  rcases le_or_gt (t^2) 2 with h|h
  · have hw : 0 ≤ weight t := smoothTransition.nonneg _
    have hu : weight t ≤ 1 := smoothTransition.le_one _
    have hd := (hasDerivAt_id' t).add ((weight_deriv t).mul
      ((cap_deriv t).sub (hasDerivAt_id' t)))
    rw [show deriv blend t = _ from hd.deriv]
    simp only [Pi.sub_apply]
    rcases hw.eq_or_lt with he|he
    · rw [← he,zero_mul,add_zero]
      linarith [extra_nonneg h]
    · nlinarith [extra_nonneg h,mul_pos he hp]
  have he : blend =ᶠ[𝓝 t] cap := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id'.pow 2)).mem_nhds h] with x hx
    exact blend_far (le_of_lt hx)
  rw [he.deriv_eq,(cap_deriv t).deriv]
  exact hp

def compress (r t : ℝ) := r * blend (t/r)

theorem smooth (r : ℝ) : ContDiff ℝ ∞ (compress r) :=
  contDiff_const.mul (blend_smooth.comp (contDiff_id.div_const _))

variable {r : ℝ} (hr : 0 < r)
include hr

theorem pos (t : ℝ) : 0 < deriv (compress r) t := by
  have hd := (blend_smooth.differentiable (by simp) (t/r)).hasDerivAt
  have he := (hd.comp t ((hasDerivAt_id' t).div_const r)).const_mul r
  rw [show deriv (compress r) t = _ from he.deriv]
  exact mul_pos hr (mul_pos (blend_deriv _) (one_div_pos.mpr hr))

theorem strict : StrictMono (compress r) := strictMono_of_deriv_pos (pos hr)

theorem embedding : Topology.IsEmbedding (compress r) :=
  (strict hr).isEmbedding_of_ordConnected (isPreconnected_range (smooth r).continuous).ordConnected

theorem near (t : ℝ) (ht : |t| ≤ r) : compress r t = t := by
  have h : |t/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr ht
  rw [compress,blend_near h,mul_div_cancel₀ _ hr.ne']

theorem zero : compress r 0 = 0 := near hr _ (by simpa using hr.le)

theorem sign (t : ℝ) : 0 ≤ compress r t ↔ 0 ≤ t := by
  simpa only [zero hr] using (strict hr).le_iff_le (a := 0) (b := t)

theorem bound (t : ℝ) : |compress r t| < 2*r := by
  rw [compress,abs_mul,abs_of_pos hr,mul_comm 2]
  exact mul_lt_mul_of_pos_left (blend_bound _) hr

end TwoLink.External.SurgerySpace.Shrink
