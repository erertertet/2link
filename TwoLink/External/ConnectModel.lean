module

public import TwoLink.External.ConnectNeck

/-!
# A compactly supported change of the normal projection

The model retains its second coordinate. On its zero set both
auxiliary cutoffs are locally one, so that the equation is exactly
the radial equation of the one-handle. Outside the support it
agrees with the old projection.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect.Neck

open scoped Topology ContDiff
open Set Function Metric Filter Trace.Ends

def taper (t : ℝ) := Real.smoothTransition (8*((9/8)^2 - t^2))

def fade (R w : ℝ) := Real.smoothTransition (2*(1-w^2 / R^2))

def scalar (R : ℝ) (z : Box) :=
  profile z.1 - taper z.1 * rise R z.2.1 * fade R z.2.2

def basic (R : ℝ) (z : Box) := profile z.1 - rise R z.2.1

def cut (R : ℝ) (z : Box) : ℝ × ℝ := (scalar R z,z.2.2)

def replacement (J : Trace.PlaneFrame) (R : ℝ) (z : Box) := J (cut R z)

def stock (z : Box) : ℝ × ℝ := (profile z.1,z.2.2)

def patch (R : ℝ) := Icc (-9/8:ℝ) (9/8) ×ˢ closedBall (0 : Cross) R

lemma taper_smooth : ContDiff ℝ ∞ taper := Real.smoothTransition.contDiff.comp (by fun_prop)
lemma fade_smooth (R : ℝ) : ContDiff ℝ ∞ (fade R) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
lemma profile_smooth : ContDiff ℝ ∞ profile := by unfold profile;fun_prop
lemma basic_smooth (R : ℝ) : ContDiff ℝ ∞ (basic R) :=
  (profile_smooth.comp contDiff_fst).sub ((rise_smooth _).comp (contDiff_fst.comp contDiff_snd))

lemma scalar_smooth (R : ℝ) : ContDiff ℝ ∞ (scalar R) :=
  (profile_smooth.comp contDiff_fst).sub (((taper_smooth.comp contDiff_fst).mul
    ((rise_smooth _).comp (contDiff_fst.comp contDiff_snd))).mul
      ((fade_smooth _).comp (contDiff_snd.comp contDiff_snd)))

lemma cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  (scalar_smooth _).prodMk (contDiff_snd.comp contDiff_snd)

lemma replacement_smooth (J : Trace.PlaneFrame) (R : ℝ) : ContDiff ℝ ∞ (replacement J R) :=
  J.contDiff.comp (cut_smooth R)

lemma patch_compact (R : ℝ) : IsCompact (patch R) := isCompact_Icc.prod (isCompact_closedBall _ _)

variable {t w R : ℝ} {z : Box}

lemma taper_zero (ht : 9/8 ≤ |t|) : taper t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs t]

lemma taper_near (ht : |t| ≤ 1) : ∀ᶠ s in 𝓝 t, taper s = 1 := by
  have hc : ContinuousAt (fun s : ℝ => 8*((9/8)^2 - s^2)) t := by fun_prop
  have hh : 1 < 8*((9/8)^2 - t^2) := by nlinarith [sq_abs t,abs_nonneg t]
  filter_upwards [hc.eventually (lt_mem_nhds hh)] with s hs
  exact Real.smoothTransition.one_of_one_le (le_of_lt hs)

lemma fade_near (R : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ), fade R s = 1 := by
  have hc : ContinuousAt (fun s : ℝ => 2*(1-s^2/R^2)) 0 := by fun_prop
  have hh : 1 < 2*(1-(0:ℝ)^2/R^2) := by norm_num
  filter_upwards [hc.eventually (lt_mem_nhds hh)] with s hs
  exact Real.smoothTransition.one_of_one_le (le_of_lt hs)

lemma scalar_germ (R : ℝ) (ht : |z.1| ≤ 1) (hw : z.2.2 = 0) :
    scalar R =ᶠ[𝓝 z] basic R := by
  have hf : ∀ᶠ s in 𝓝 z.2.2, fade R s = 1 := by rw [hw]; exact fade_near R
  filter_upwards [continuousAt_fst.eventually (taper_near ht),
    continuousAt_snd.snd.eventually hf] with p hp hq
  simp [scalar,basic,hp,hq]

lemma le_one_of_zero (h : basic R z = 0) : |z.1| ≤ 1 := by
  unfold basic profile at h
  nlinarith [rise_nonneg R z.2.1,sq_abs z.1]

lemma cut_zero_iff : cut R z = 0 ↔ basic R z = 0 ∧ z.2.2 = 0 := by
  change (scalar R z,z.2.2) = ((0:ℝ),0) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h,hw⟩
    have hn : 0 ≤ taper z.1 * rise R z.2.1 * fade R z.2.2 :=
      mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (rise_nonneg _ _))
        (Real.smoothTransition.nonneg _)
    have ht : |z.1| ≤ 1 := by unfold scalar profile at h;nlinarith [sq_abs z.1]
    exact ⟨(scalar_germ R ht hw).self_of_nhds.symm.trans h,hw⟩
  rintro ⟨h,hw⟩
  exact ⟨(scalar_germ R (le_one_of_zero h) hw).self_of_nhds.trans h,hw⟩

lemma replacement_zero (J : Trace.PlaneFrame) :
    replacement J R z = 0 ↔ basic R z = 0 ∧ z.2.2 = 0 := by
  rw [replacement,map_eq_zero_iff _ J.injective,cut_zero_iff]

variable (hR : 0 < R)
include hR

lemma fade_zero (hw : R ≤ |w|) : fade R w = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hh : 1 ≤ w^2/R^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_abs w])
  linarith

lemma cut_outside (hz : z ∉ patch R) : cut R z = stock z := by
  by_cases ht : 9/8 ≤ |z.1|
  · simp [cut,scalar,taper_zero ht,stock]
  have hn : R ≤ ‖z.2.1‖ ∨ R ≤ |z.2.2| := by
    by_contra! h
    apply hz
    exact ⟨⟨by linarith [neg_le_abs z.1],by linarith [le_abs_self z.1]⟩,
      mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def,Real.norm_eq_abs];exact (max_lt h.1 h.2).le)⟩
  rcases hn with hu | hw
  · simp [cut,scalar,(rise_zero hR).mpr hu,stock]
  simp [cut,scalar,fade_zero hR hw,stock]

end TwoLink.External.Meridian.Connect.Neck
