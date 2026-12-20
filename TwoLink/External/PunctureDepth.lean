module

public import TwoLink.External.PunctureAngular
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Interpolating the depth coordinate

The chart stays close to the viewpoint away from the disk centers.
Inside each slope interval a smooth weight brings its middle depth to
that of the disk. Convexity keeps the entire interpolation in the open
unit ball. The fifth coordinate still enters affinely with the same
positive coefficient on every ray.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric Polar

variable {m : ℕ} {L : TwoLink m} {D : SliceDisks L}

namespace Projection

variable {P : Projection D}

namespace Radius

variable (R : P.Radius)

def weight (i : Fin m) : ContDiffBump (slope i) :=
  ⟨R.r / 2,R.r,half_pos R.pos,half_lt_self R.pos⟩

lemma weight_at (i : Fin m) : R.weight i (slope i) = 1 :=
  (R.weight i).one_of_mem_closedBall (mem_closedBall_self (R.weight i).rIn_pos.le)

lemma weight_zero {q : ℝ} {i : Fin m} (h : ¬ |q - slope i| < R.r) :
    R.weight i q = 0 :=
  (R.weight i).zero_of_le_dist (by rw [Real.dist_eq]; exact le_of_not_gt h)

lemma other_zero {q : ℝ} {i j : Fin m} (h : |q - slope i| < R.r) (hji : j ≠ i) :
    R.weight j q = 0 := by
  apply R.weight_zero
  intro h'
  have h₁ := slope_gap hji
  have h₂ := abs_sub_le (slope j) q (slope i)
  rw [abs_sub_comm (slope j) q] at h₂
  linarith [R.bound]

end Radius

namespace Background

variable {R : P.Radius} {Q : ℝ} (B : P.Background R Q)

def baseDepth (u : Base) : ℝ :=
  2 * B.δ + ∑ i : Fin m, R.weight i u.2 * (P.depth i u.1 - 2 * B.δ)

def value (u : Base) (t : ℝ) := B.baseDepth u + B.δ * t

lemma smooth {u : Base} (hu : u.1 ∈ sourceBall) : ContDiffAt ℝ ∞ B.baseDepth u := by
  refine contDiffAt_const.add (ContDiffAt.sum ?_)
  intro i _
  exact ((R.weight i).contDiff.contDiffAt.comp u contDiffAt_snd).mul
    (((P.depth_smooth i hu).comp u contDiffAt_fst).sub contDiffAt_const)

lemma patch_value {i : Fin m} {u : Base} (h : |u.2 - slope i| < R.r) (t : ℝ) :
    B.value u t = (1 - R.weight i u.2) * (B.δ * (2+t)) +
      R.weight i u.2 * (P.depth i u.1 + B.δ * t) := by
  unfold value baseDepth
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [R.other_zero h hji,zero_mul])
    (by simp)]
  ring

lemma middle (z : E 3) (i : Fin m) : B.value (z,slope i) 0 = P.depth i z := by
  rw [B.patch_value (i := i) (by simpa using R.pos)]
  simp [R.weight_at]

lemma away_value {u : Base} (h : ¬∃ i : Fin m, |u.2 - slope i| < R.r) (t : ℝ) :
    B.value u t = B.δ * (2+t) := by
  unfold value baseDepth
  rw [Finset.sum_eq_zero (fun i _ => by rw [R.weight_zero (fun e => h ⟨i,e⟩),zero_mul])]
  ring

lemma point_mix (u : Base) (a b w : ℝ) :
    P.point (P.ray u) ((1-w)*a + w*b) =
      (1-w) • P.point (P.ray u) a + w • P.point (P.ray u) b := by
  unfold Perspective.point
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,
    sub_add_cancel,one_smul,add_smul]

lemma good {u : Base} (hu : u ∈ region Q) (hr : ‖u.1‖ ≤ R.r)
    {t : ℝ} (ht : |t| ≤ 1) :
    0 < B.value u t ∧ P.point (P.ray u) (B.value u t) ∈ ball 0 1 := by
  have h₁ : 0 < B.δ * (2+t) := mul_pos B.pos (by linarith [(abs_le.mp ht).1])
  have h₂ := (B.low u hu t ht).1
  by_cases h : ∃ i : Fin m, |u.2 - slope i| < R.r
  · obtain ⟨i,hi⟩ := h
    have hδ : |B.δ * t| ≤ R.r := by
      rw [abs_mul,abs_of_pos B.pos]
      exact (mul_le_of_le_one_right B.pos.le ht).trans B.bound
    have hp := (R.patch i u _ hr hi hδ).2.2
    have ha : 0 ≤ 1 - R.weight i u.2 := sub_nonneg.mpr (R.weight i).le_one
    have hb : 0 ≤ R.weight i u.2 := (R.weight i).nonneg
    rw [B.patch_value hi,point_mix]
    refine ⟨?_,(convex_ball (0 : E 5) 1) h₂ hp.2 ha hb (sub_add_cancel _ _)⟩
    exact (convex_Ioi (0 : ℝ)) h₁ hp.1 ha hb (sub_add_cancel _ _)
  · rw [B.away_value h]
    exact ⟨h₁,h₂⟩

lemma hit {u : Base} (hu : u ∈ region Q) (hr : ‖u.1‖ ≤ R.r)
    {t : ℝ} (ht : |t| ≤ 1) {j : Fin m} {x : E 3} (hx : x ∈ sourceBall)
    (he : P.point (P.ray u) (B.value u t) = D.disk j x) :
    x = u.1 ∧ u.2 = slope j := by
  by_cases h : ∃ i : Fin m, |u.2 - slope i| < R.r
  · obtain ⟨i,hi⟩ := h
    have hdir : P.dir j x = P.ray u := by
      rw [Perspective.dir,← he,P.angle_point _ (B.good hu hr ht).1.ne']
    obtain ⟨rfl,hx',hq⟩ := (R.patch i u 0 hr hi (by simpa using R.pos.le)).2.1 j x hx hdir
    exact ⟨hx',hq⟩
  · have hl := (B.low u hu t ht).2 j x hx
    rw [B.away_value h] at he
    have hf := P.height_point (P.ray u) (B.δ * (2+t))
    rw [he] at hf
    exact False.elim (hl.ne hf.symm)

end Background

end Projection

end TwoLink.External.Puncture
