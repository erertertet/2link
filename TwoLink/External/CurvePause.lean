module

public import TwoLink.External.CurveTube
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning from an incoming arc into a vertical segment

On the transition interval we follow the first curve at a modified
time and simultaneously translate in the second direction. Each time
function is nondecreasing and they never stop simultaneously. Thus a
height which increases on the incoming curve, and at unit speed
vertically, still has positive derivative on the rounded curve.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Filter Set Topology Real
open scoped ContDiff

variable {c e t : ℝ}

lemma deriv_lower {f : ℝ → ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f c)
    (hle : ∀ᶠ t in 𝓝[<] c, f t - d*t ≤ f c - d*c) : d ≤ deriv f c := by
  apply ge_of_tendsto (hf.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c))
  filter_upwards [hle,self_mem_nhdsWithin] with t ht htc
  rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr htc)]
  linarith

def blend (c e t : ℝ) := smoothTransition ((t-c)/(e-c))

def pause (c e t : ℝ) := t + (e-t)*blend c e t

def rise (c e t : ℝ) := (t-c)*blend c e t

lemma blend_smooth (c e : ℝ) : ContDiff ℝ ∞ (blend c e) := by unfold blend; fun_prop

lemma pause_smooth (c e : ℝ) : ContDiff ℝ ∞ (pause c e) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul (blend_smooth c e))

lemma rise_smooth (c e : ℝ) : ContDiff ℝ ∞ (rise c e) :=
  (contDiff_id.sub contDiff_const).mul (blend_smooth c e)

lemma blend_mono (h : c < e) : Monotone (blend c e) :=
  fun _ _ ht => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr h.le))

lemma blend_before (h : c < e) (ht : t ≤ c) : blend c e t = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

lemma blend_after (h : c < e) (ht : e ≤ t) : blend c e t = 1 :=
  smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

lemma pause_before (h : c < e) (ht : t ≤ c) : pause c e t = t := by
  rw [pause,blend_before h ht,mul_zero,add_zero]

lemma rise_before (h : c < e) (ht : t ≤ c) : rise c e t = 0 := by
  rw [rise,blend_before h ht,mul_zero]

lemma pause_after (h : c < e) (ht : e ≤ t) : pause c e t = e := by
  rw [pause,blend_after h ht,mul_one,add_sub_cancel]

lemma rise_after (h : c < e) (ht : e ≤ t) : rise c e t = t-c := by
  rw [rise,blend_after h ht,mul_one]

lemma rise_mem (ht : t ∈ Icc c e) : rise c e t ∈ Icc 0 (e-c) := by
  refine ⟨mul_nonneg (sub_nonneg.mpr ht.1) (smoothTransition.nonneg _),?_⟩
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.1) (smoothTransition.le_one _)).trans
    (by linarith [ht.2])

lemma pause_mem (h : c < e) (ht : c ≤ t) : pause c e t ∈ Icc c e := by
  rcases le_total e t with he|he
  · rw [pause_after h he]
    exact ⟨h.le,le_rfl⟩
  have hb : blend c e t ∈ Icc 0 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  refine ⟨ht.trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr he) hb.1)),?_⟩
  unfold pause
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr he) hb.2]

lemma weighted_speed (h : c < e) (ht : c ≤ t) {w : ℝ} (hw : 0 < w) :
    0 < w * deriv (pause c e) t + deriv (rise c e) t := by
  rcases le_or_gt t e with he | he
  · have hb : blend c e t ∈ Icc 0 1 :=
      ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    have hd : 0 ≤ deriv (blend c e) t := (blend_mono h).deriv_nonneg
    have hb' := ((blend_smooth c e).differentiable (by simp) t).hasDerivAt
    have hp : deriv (pause c e) t = 1 + (-1 * blend c e t + (e-t) * deriv (blend c e) t) :=
      ((hasDerivAt_id t).add (((hasDerivAt_id t).const_sub e).mul hb')).deriv
    have hr : deriv (rise c e) t = 1 * blend c e t + (t-c) * deriv (blend c e) t :=
      (((hasDerivAt_id t).sub_const c).mul hb').deriv
    rw [hp,hr]
    have hh := mul_nonneg (sub_nonneg.mpr he) hd
    have hh' := mul_nonneg (sub_nonneg.mpr ht) hd
    rcases hb.1.eq_or_lt with hz|hz
    · rw [← hz]
      exact add_pos_of_pos_of_nonneg (mul_pos hw (by linarith)) (by linarith)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hw.le (by linarith [hb.2])) (by linarith)
  · have hp : pause c e =ᶠ[𝓝 t] fun _ => e :=
      Filter.Eventually.mono (Ioi_mem_nhds he) fun _ (hx : e < _) => pause_after h hx.le
    have hr : rise c e =ᶠ[𝓝 t] fun z => z-c :=
      Filter.Eventually.mono (Ioi_mem_nhds he) fun _ (hx : e < _) => rise_after h hx.le
    rw [hp.deriv_eq,deriv_const,hr.deriv_eq,deriv_sub_const,deriv_id'']
    simp

lemma rounded_speed (h : c < e) (ht : c ≤ t) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (pause c e t)) (hg' : 0 < deriv g (pause c e t)) :
    0 < deriv (fun v => g (pause c e v) + rise c e v) t := by
  have hp := (pause_smooth c e).differentiable (by simp) t
  have hr := (rise_smooth c e).differentiable (by simp) t
  have he : deriv (fun v => g (pause c e v) + rise c e v) t =
      deriv g (pause c e t) * deriv (pause c e) t + deriv (rise c e) t :=
    ((hg.hasDerivAt.comp t hp.hasDerivAt).add hr.hasDerivAt).deriv
  rw [he]
  exact weighted_speed h ht hg'

end TwoLink.External.Curve
