module

public import TwoLink.External.MorseCancelRay
public import TwoLink.External.MorseCancelLocal

/-!
# Removing the critical point in the upper one-handle chart

On the central tube use an affine height in the signed axial direction.
Away from the axis the old height grows under radial dilation of the
positive coordinates and the weight of the new, lower height decreases.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

namespace Window

variable {u a β e δ : ℝ} (W : Window u a (β-e) (β+e)) (p : Sphere 0)
  {z : E 1 × E 2}

def upper (δ : ℝ) (z : E 1 × E 2) : ℝ :=
  mix (stop δ z.2) (β+height z) (W.highAxis (axial p z.1))

lemma upper_smooth (δ : ℝ) : ContDiff ℝ ∞ (W.upper p δ) := by
  have hs := (stop_smooth 2 δ).comp (contDiff_snd (E := E 1))
  have hh : ContDiff ℝ ∞ (fun z : E 1 × E 2 => β + height z) := contDiff_const.add height_smooth
  have hl : ContDiff ℝ ∞ (fun z : E 1 × E 2 => W.highAxis (axial p z.1)) :=
    W.high_smooth.comp ((axial_smooth p).comp contDiff_fst)
  exact ((contDiff_const.sub hs).mul hh).add (hs.mul hl)

lemma upper_eq (hδ : 0 < δ) (hz : 2*δ ≤ ‖z.2‖^2) :
    W.upper p δ z = β + height z := by
  rw [upper,stop_far hδ hz,mix_left]

lemma upper_out (he : 0 < e) (hδ : 0 < δ) (h : 8*δ ≤ e)
    (hh : |height z| ≤ 2*e) (hw : e^2 < width z) :
    W.upper p δ z = β+height z := by
  apply W.upper_eq p hδ
  by_contra! hn
  rw [width] at hw
  have hu : ‖z.1‖^2 ≤ 3*e := by
    rw [height,abs_le] at hh
    linarith [hh.1]
  have hv : ‖z.2‖^2 ≤ e/4 := by linarith
  nlinarith [mul_le_mul hu hv (sq_nonneg _) (by positivity)]

lemma upper_axis (he : 0 < e) (hz : z ∈ block 1 2 e) :
    W.highAxis (axial p z.1) ∈ Icc a (β-e) := by
  have hb := block_bound hz
  have hu : ‖z.1‖^2 ≤ ‖z‖^2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le _)
  apply W.high_range
  linarith [axial_sq p z.1,W.ua,W.ab]

lemma upper_range (he : 0 < e) (hz : z ∈ block 1 2 e) (hh : |height z| ≤ e) :
    W.upper p δ z ∈ Icc u (β+e) := by
  obtain ⟨hl,hr⟩ := W.upper_axis p he hz
  rw [abs_le] at hh
  apply mix_range (stop_bound _ _)
  · constructor <;> linarith [W.ua,W.ab,hh.1,hh.2]
  exact ⟨W.ua.le.trans hl,hr.trans W.bv.le⟩

lemma upper_axial (h : stop δ z.2 = 1) : AxisSlope (W.upper p δ) z := by
  let q (t : ℝ) := (z.1+t • p.val,z.2)
  have hs : ContDiff ℝ ∞ q :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  refine ⟨q,by simp [q],hs.contDiffAt,W.k,W.k_pos.ne',?_⟩
  have hd := (W.high_deriv (axial p z.1 + 0)).comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add (axial p z.1))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by simp [q,upper,h,axial_line]

lemma upper_slope (he : 0 < e) (hδ : 0 < δ) (hz : z ∈ block 1 2 e)
    (hh : |height z| ≤ e) : AxisSlope (W.upper p δ) z := by
  by_cases hm : stop δ z.2 = 1
  · exact W.upper_axial p hm
  have ht := (stop_bound _ _).2.lt_of_ne hm
  have hw : z.2 ≠ 0 := fun he => hm (stop_near hδ (by simpa [he] using hδ.le))
  let q (t : ℝ) := (z.1,(1+t) • z.2)
  have hs : ContDiff ℝ ∞ q := contDiff_const.prodMk
    ((contDiff_const.add contDiff_id).smul contDiff_const)
  obtain ⟨j,hj,hd⟩ := stop_deriv hδ z.2
  have hf : HasDerivAt (fun t => β+height (q t)) (2*‖z.2‖^2) 0 :=
    ((grow_deriv z.2).sub_const (‖z.1‖^2)).const_add β
  have hl := hasDerivAt_const (0:ℝ) (W.highAxis (axial p z.1))
  have hq : q 0 = z := by simp [q]
  have hv := mix_deriv hd hf hl
  refine ⟨q,hq,hs.contDiffAt,_,?_,hv⟩
  simp only [hq,add_zero,one_smul,mix,mul_zero]
  have h₁ : W.highAxis (axial p z.1) ≤ β+height z :=
    (W.upper_axis p he hz).2.trans (by linarith [(abs_le.mp hh).1])
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht)
    (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))))
    (mul_nonneg_of_nonpos_of_nonpos hj (sub_nonpos.mpr h₁))).ne'

end Window
end TwoLink.External.Morse.Cancellation
