module

public import TwoLink.External.MorseCancelTangent
public import TwoLink.External.SurgeryPolar

/-!
# Angular coordinates relative to a pole and the antipode
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold

variable {n : ℕ}

def opposite (q : Sphere n) : Sphere n :=
  ⟨-q.val,by simp [norm_eq_of_mem_sphere q]⟩

lemma sphere_ne (q : Sphere n) : q.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere q]; norm_num)

lemma unit_val_eq (q : Sphere n) : unit q.val = q := by
  simpa only [one_smul] using unit_smul q one_pos

lemma pole_bound (p q : Sphere n) : axial p q.val ∈ Icc (-1) 1 := by
  have h := axial_bound p q.val
  rw [norm_eq_of_mem_sphere q] at h
  exact abs_le.mp h

lemma pole_max (p q : Sphere n) (h : axial p q.val = 1) : q = p := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real q.val p.val
  rw [norm_eq_of_mem_sphere p,norm_eq_of_mem_sphere q,show inner ℝ q.val p.val = 1 from h] at he
  nlinarith

lemma pole_min (p q : Sphere n) (h : axial p q.val = -1) : q = opposite p := by
  apply pole_max
  rw [axial,opposite,inner_neg_right]
  exact neg_eq_iff_eq_neg.mpr h

lemma opposite_axial (q : Sphere n) : axial q (opposite q).val = -1 := by
  rw [opposite,axial,inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere q,one_pow]

lemma opposite_ne (p : Sphere n) : opposite p ≠ p := by
  intro he
  have hh := opposite_axial p
  rw [he,axial_self] at hh
  norm_num at hh

lemma side_split (p : Sphere 0) {v : E 1} (h : v ≠ 0) :
    (0 < axial p v ∧ unit v = p) ∨ (axial p v < 0 ∧ unit v = opposite p) := by
  have he := axial_one_sq p (unit v).val
  rw [norm_eq_of_mem_sphere] at he
  have hh : axial p v = ‖v‖ * axial p (unit v).val := by
    rw [unit_val h,axial_smul,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hu|hu
  · left
    exact ⟨by rw [hh,hu,mul_one]; exact norm_pos_iff.mpr h,pole_max _ _ hu⟩
  right
  exact ⟨by rw [hh,hu,mul_neg_one]; exact neg_neg_of_pos (norm_pos_iff.mpr h),pole_min _ _ hu⟩

lemma sphere_val_smooth (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 (n+1)) ∞ (fun q : Sphere n => q.val) := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere (E := E (n+1)) (n := n)

end TwoLink.External.Morse.Cancellation
