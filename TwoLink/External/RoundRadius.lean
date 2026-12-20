module

public import TwoLink.External.MorseBallProfile
public import TwoLink.External.HorizontalTube

/-!
# Rounding the norm in the new meridian disk

The profile is quadratic at the centre and equal to the norm outside
the unit disk. It has strictly positive derivative along every outward
ray off the centre.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Round

open Set Function Filter Topology Metric
open scoped Topology ContDiff

def R : Profile (1/2) := (Profile.exists_profile (by norm_num) (by norm_num)).some

def r (t : ℝ) : ℝ := if t ≤ 1 then R.g t else t

lemma le_one {t : ℝ} (h : t ≤ 1) : r t = R.g t := ite_eq_left h

lemma ge_one {t : ℝ} (h : 1 ≤ t) : r t = t := by
  rcases h.eq_or_lt with rfl|ht
  · exact (le_one le_rfl).trans R.one
  exact ite_eq_right ht.not_ge

lemma zero : r 0 = 1/2 := (le_one zero_le_one).trans R.zero

lemma near {t : ℝ} (ht : t ≤ 1) : r =ᶠ[𝓝 t] R.g := by
  rcases ht.eq_or_lt with rfl|hl
  · filter_upwards [R.far] with u hu
    exact (le_total u 1).elim le_one fun h => (ge_one h).trans hu.symm
  exact (gt_mem_nhds hl : ∀ᶠ u in 𝓝 t, u < 1).mono fun _ hu => le_one hu.le

lemma away {t : ℝ} (ht : 1 ≤ t) : r =ᶠ[𝓝 t] id := by
  rcases ht.eq_or_lt with rfl|hl
  · exact (near le_rfl).trans R.far
  exact (lt_mem_nhds hl : ∀ᶠ u in 𝓝 t, 1 < u).mono fun _ hu => ge_one hu.le

lemma smooth : ContDiff ℝ ∞ r := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases le_total t 1 with h|h
  · exact R.smooth.contDiffAt.congr_of_eventuallyEq (near h)
  exact contDiffAt_id.congr_of_eventuallyEq (away h)

lemma slope {t : ℝ} (ht : 0 < t) : 0 < deriv r t := by
  rcases le_total t 1 with h|h
  · rw [(near h).deriv_eq]; exact R.regular t ⟨ht,h⟩
  rw [(away h).deriv_eq,deriv_id]; norm_num

lemma mono : StrictMonoOn r (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) smooth.continuous.continuousOn
  rw [interior_Ici]
  exact fun _ ht => slope ht

lemma low {t : ℝ} (ht : 0 ≤ t) : 1/2 ≤ r t := by
  rw [← zero]
  exact mono.monotoneOn (mem_Ici.mpr le_rfl) ht ht

lemma high {t : ℝ} (ht : 0 ≤ t) (h : t < 2) : r t < 2 :=
  (mono ht (show (2:ℝ) ∈ Ici 0 by norm_num) h).trans_eq (ge_one one_le_two)

def radius (v : E 2) : ℝ := r ‖v‖

lemma positive (v : E 2) : 0 < radius v := lt_of_lt_of_le (by norm_num) (low (norm_nonneg v))

lemma radius_zero : radius 0 = 1/2 := by rw [radius,norm_zero,zero]

lemma far {v : E 2} (h : 1 ≤ ‖v‖) : radius v = ‖v‖ := ge_one h

lemma quadratic : ∀ᶠ v : E 2 in 𝓝 0, radius v = 1/2 + R.scale^2 * ‖v‖^2 := by
  have hp : ‖(0:E 2)‖ < R.cut := by rw [norm_zero]; exact R.small
  have h : ‖(0:E 2)‖ < 1 := by simp
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp),
    continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with v hv hw
  rw [radius,le_one hw.le,R.near _ hv,mul_pow]

lemma radius_smooth : ContDiff ℝ ∞ radius := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst v
    exact (contDiffAt_const.add (contDiffAt_const.mul
      (contDiff_norm_sq ℝ).contDiffAt)).congr_of_eventuallyEq quadratic
  exact smooth.contDiffAt.comp v (contDiffAt_norm ℝ hv)

lemma radial (v : E 2) :
    HasDerivAt (fun t : ℝ => radius ((1+t) • v)) (deriv r ‖v‖ * ‖v‖) 0 := by
  have ha : HasDerivAt (fun t : ℝ => (1+t)*‖v‖) ‖v‖ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const ‖v‖
  have h := ((smooth.differentiable (by simp) _).hasDerivAt).comp 0 ha
  simp only [add_zero,one_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
  rw [radius,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t)]
  rfl

end TwoLink.External.FibreBody.Height.Round
