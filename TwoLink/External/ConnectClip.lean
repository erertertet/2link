module

public import TwoLink.External.MeridianTrace
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Radial retractions of the completed zero levels

Above radius three quarters the zero levels consist precisely of
rays through the corresponding link component. Radial clipping
therefore gives a retraction to any sufficiently large closed ball,
and this retraction preserves path components.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology unitInterval
open Set Function Filter Metric SurgerySpace

variable {m : ℕ} {L : TwoLink m} (M : Trace L) (i : Fin m) {r : ℝ}

def clip (r : ℝ) (z : E 5) : E 5 := (r / max r ‖z‖) • z

lemma clip_le (hr : 0 < r) {z : E 5} (hz : ‖z‖ ≤ r) : clip r z = z := by
  rw [clip,max_eq_left hz,div_self hr.ne',one_smul]

lemma clip_ge (hr : 0 < r) {z : E 5} (hz : r ≤ ‖z‖) : clip r z = r • (unit z).val := by
  have hn : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
  rw [clip,max_eq_right hz,unit_val hn,div_eq_mul_inv,mul_smul]

lemma clip_norm (hr : 0 < r) (z : E 5) : ‖clip r z‖ = min r ‖z‖ := by
  rcases le_total ‖z‖ r with h | h
  · rw [clip_le hr h,min_eq_right h]
  rw [clip_ge hr h,min_eq_left h,norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,
    mul_one]

lemma clip_mem (hr : 3/4 < r) {z : E 5} (hz : z ∈ (M.P i).locus) :
    clip r z ∈ (M.P i).locus := by
  have hp : 0 < r := by linarith
  rcases le_total ‖z‖ r with h | h
  · rwa [clip_le hp h]
  have hn : 3/4 < ‖clip r z‖ := by rw [clip_norm hp,min_eq_left h];exact hr
  rw [M.radial i hn,clip_ge hp h,unit_smul _ hp]
  exact (M.radial i (hr.trans_le h)).mp hz

def trim (hr : 3/4 < r) (x : (M.P i).Space) : (M.P i).Space :=
  ⟨_,M.clip_mem i hr x.property⟩

lemma trim_val (hr : 3/4 < r) (x : (M.P i).Space) : (M.trim i hr x).val = clip r x.val := rfl

lemma trim_le (hr : 3/4 < r) (x : (M.P i).Space) : ‖(M.trim i hr x).val‖ ≤ r := by
  rw [M.trim_val,clip_norm (by linarith : 0 < r)]
  exact min_le_left _ _

lemma trim_fixed (hr : 3/4 < r) (x : (M.P i).Space) (hx : ‖x.val‖ ≤ r) :
    M.trim i hr x = x := Subtype.ext (clip_le (by linarith : 0 < r) hx)

lemma trim_continuous (hr : 3/4 < r) : Continuous (M.trim i hr) := by
  have h (x : (M.P i).Space) : max r ‖x.val‖ ≠ 0 := ne_of_gt (lt_max_of_lt_left (by linarith))
  exact (continuous_const.div (continuous_const.max continuous_subtypeVal.norm) h).smul
    continuous_subtypeVal |>.subtype_mk _

lemma trim_joined (hr : 3/4 < r) (x : (M.P i).Space) : Joined (M.trim i hr x) x := by
  let ρ (t : I) := r + (t:ℝ) * ‖x.val‖
  have hs (t : I) : 3/4 < ρ t := hr.trans_le (le_add_of_nonneg_right
    (mul_nonneg t.property.1 (norm_nonneg _)))
  have hc : Continuous ρ := by unfold ρ;fun_prop
  have hn (t : I) : max (ρ t) ‖x.val‖ ≠ 0 :=
    ne_of_gt (lt_max_of_lt_left (by linarith [hs t]))
  refine ⟨⟨⟨fun t => M.trim i (hs t) x,?_⟩,?_,?_⟩⟩
  · exact ((hc.div (hc.max continuous_const) hn).smul continuous_const).subtype_mk _
  · apply Subtype.ext
    change clip (ρ 0) x.val = clip r x.val
    simp [ρ]
  exact M.trim_fixed i (hs 1) x (by simp [ρ];linarith)

end TwoLink.External.Meridian.Trace
