module

public import TwoLink.External.FramePolar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Interpolating the stabilized surgery transition

In the two radial directions the exchange acts by a quarter-turn.
On the tangent directions it acts by positive rescaling. The whole
segment to the identity therefore consists of invertible maps.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Transition

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Product SurgerySpace

variable {k : ℕ} {z : New}

abbrev Row (k : ℕ) := W 1 4 k

def permute (k : ℕ) : Row k →L[ℝ] V 3 2 :=
  (ContinuousLinearMap.snd ℝ _ _).prod (angular 1 4 k)

def turn (k : ℕ) (z : New) : Row k →L[ℝ] Row k :=
  let D := (fderiv ℝ exchange (includePoint z)).comp (permute k)
  (((ContinuousLinearMap.fst ℝ _ _).comp D).prod (middle 1 4 k)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp D)

lemma turn_apply (hz : z.2 ≠ 0) (a : E 2) (b : E k) (c : E 4) :
    turn k z ((a,b),c) = ((alpha z a c,b),beta z a c) := by
  have h := exchange_deriv hz a c
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (Prod.ext h₁ rfl) h₂

lemma turn_smooth (hz : z.2 ≠ 0) (k : ℕ) :
    ContMDiffAt (I 3 2) 𝓘(ℝ,Row k →L[ℝ] Row k) ∞ (turn k) z := by
  have h := ((exchange_smooth hz).fderiv_right (m := ∞) (by simp)).contMDiffAt.comp z
    (include_smooth z)
  have hd := h.clm_comp (contMDiffAt_const (c := permute k))
  have h₁ := (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ (E 2) (E 4))).clm_comp hd
  have h₂ := (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ (E 2) (E 4))).clm_comp hd
  exact clm_pair (clm_pair h₁ (contMDiffAt_const (c := middle 1 4 k))) h₂

def blend (k : ℕ) (z : New) (t : ℝ) : Row k →L[ℝ] Row k :=
  (1-t) • ContinuousLinearMap.id ℝ _ + t • turn k z

@[simp] lemma blend_one (k : ℕ) (z : New) : blend k z 1 = turn k z := by
  apply ContinuousLinearMap.ext
  intro v
  simp [blend]

@[simp] lemma blend_zero (k : ℕ) (z : New) :
    blend k z 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro v
  simp [blend]

lemma radial_vanish {t u v : ℝ} (h₁ : (1-t)*u + t*(-v) = 0)
    (h₂ : (1-t)*v + t*u = 0) : u = 0 ∧ v = 0 := by
  have hp : 0 < (1-t)^2 + t^2 := by nlinarith [sq_nonneg (t-1/2)]
  constructor
  · apply (mul_eq_zero.mp (show ((1-t)^2 + t^2)*u = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1-t)*h₁ + t*h₂
  · apply (mul_eq_zero.mp (show ((1-t)^2 + t^2)*v = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1-t)*h₂ - t*h₁

lemma positive_coeff {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    0 < 1 - t + t*r := by
  rcases ht.2.eq_or_lt with h | h
  · simpa [h] using hr
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg ht.1 hr.le)

lemma blend_invertible (hz : z.2 ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (blend k z t).IsInvertible := by
  apply Match.invertible rfl
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a,b⟩,c⟩ he
  change (1-t) • ((a,b),c) + t • turn k z ((a,b),c) = 0 at he
  rw [turn_apply hz] at he
  have h₁ : (1-t) • a + t • alpha z a c = 0 := congrArg Prod.fst (congrArg Prod.fst he)
  have h₂ : (1-t) • c + t • beta z a c = 0 := congrArg Prod.snd he
  have h₃ : (1-t) • b + t • b = 0 := congrArg Prod.snd (congrArg Prod.fst he)
  rw [← add_smul,sub_add_cancel,one_smul] at h₃
  have h₄ := congrArg (radius (unit z.2)) h₁
  have h₅ := congrArg (radius z.1) h₂
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,alpha_radius] at h₄
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,beta_radius] at h₅
  obtain ⟨ha,hc⟩ := radial_vanish h₄ h₅
  rw [alpha,ha,hc,zero_smul,sub_zero,sub_zero,smul_smul,← add_smul] at h₁
  rw [beta,ha,hc,zero_smul,sub_zero,add_zero,smul_smul,← add_smul] at h₂
  have hr := norm_pos_iff.mpr hz
  have hu := (smul_eq_zero.mp h₁).resolve_left (positive_coeff ht (inv_pos.mpr hr)).ne'
  have hv := (smul_eq_zero.mp h₂).resolve_left (positive_coeff ht hr).ne'
  exact Prod.ext (Prod.ext hu h₃) hv

end TwoLink.External.FrameTube.Transition
