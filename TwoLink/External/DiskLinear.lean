module

public import TwoLink.External.DiskPath
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Oriented linear germs and the relative disk theorem

Transvections and positive stretches extend by following straight paths
of nonsingular matrices. Decompose each determinant-one matrix into such
germs, using elementary two-coordinate diagonal factorizations.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar.Disk

open scoped ContDiff Topology
open Function Set Filter Metric Matrix

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ


def operator (A : Mat) : E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap ((LinearMap.toMatrixAlgEquiv
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm A)

lemma op_one : operator 1 = ContinuousLinearMap.id ℝ (E n) := by
  rw [operator,map_one]
  rfl

lemma op_line (A : Mat) (t : ℝ) :
    operator (1 + t • A) = ContinuousLinearMap.id ℝ (E n) + t • operator A := by
  rw [← op_one]
  simp only [operator,map_add,map_smul]

lemma op_prod (A B : Mat) :
    operator (A * B) = (operator A).comp (operator B) := by
  rw [operator,map_mul]
  rfl

lemma op_det (A : Mat) : LinearMap.det (operator A).toLinearMap = A.det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  exact congrArg Matrix.det ((LinearMap.toMatrixAlgEquiv b).apply_symm_apply A)

lemma op_inj {A : Mat} (h : A.det ≠ 0) : Injective (operator A) := by
  change Injective (operator A).toLinearMap
  rw [← LinearMap.ker_eq_bot,← LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.isUnit_iff_isUnit_det,op_det]
  exact isUnit_iff_ne_zero.mpr h

lemma op_extends_mul {A B : Mat} (ha : Extends (operator A)) (hb : Extends (operator B)) :
    Extends (operator (A * B)) := by
  rw [op_prod]
  exact ha.comp hb (operator B).continuous.continuousAt (map_zero _)

variable [NeZero n]

lemma linear_step (A : Mat) (h : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t • A).det ≠ 0) :
    Extends (operator (1+A)) := by
  let F (t : ℝ) := (operator (1 + t • A) : E n → E n)
  have hf : Carries (𝓝 0) (F 0) (F 1) := by
    refine extend_germs isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one ?_ ?_ ?_
    · intro t _ x _
      have he : uncurry F = fun p : ℝ × E n => p.2 + p.1 • operator A p.2 := by
        funext p
        simp [uncurry,F,op_line]
      rw [he]
      fun_prop
    · intro t ht
      unfold F
      rw [(operator _).hasFDerivAt.fderiv]
      exact op_inj (h t ht)
    · intro t _
      simp [F]
  have he : F 0 = id := by
    funext x
    simp [F,op_one]
  rw [he,show F 1 = operator (1+A) from by simp [F]] at hf
  exact hf

lemma transvection_extends {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    Extends (operator (transvection i j c)) := by
  apply linear_step (single i j c)
  intro t _
  rw [smul_single]
  exact (det_transvection_of_ne i j hij (t • c)).trans_ne one_ne_zero

def stretch (k : ℕ) [NeZero k] (c : ℝ) : Matrix (Fin k) (Fin k) ℝ := diagonal (fun i => if i = 0 then c else 1)

@[simp] lemma det_stretch (c : ℝ) : (stretch n c).det = c := by
  simp [stretch,det_diagonal]

lemma stretch_extends {c : ℝ} (hc : 0 < c) : Extends (operator (stretch n c)) := by
  have hline (t : ℝ) :
      (1 : Mat) + t • single 0 0 (c-1) = stretch n (1 + t * (c-1)) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases h : i = 0 <;> simp [stretch,single_apply,h]
      grind
    simp [stretch,h,single_apply]
    grind
  have he : stretch n c = 1 + (single 0 0 (c-1) : Mat) := by simpa using (hline 1).symm
  rw [he]
  apply linear_step
  intro t ht
  rw [hline,det_stretch]
  exact ne_of_gt (by nlinarith [ht.2,mul_nonneg ht.1 hc.le,mul_nonneg (sub_nonneg.mpr ht.2) hc.le])


/-- The elementary diagonal operator with entries c and c⁻¹ is a
product of six transvections. -/
lemma diagonal_factors {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) {c : ℝ} (hc : c ≠ 0) :
    diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) =
      transvection i j c * (transvection j i (-c⁻¹) * (transvection i j c *
        (transvection i j (-1) * (transvection j i 1 * transvection i j (-1))))) := by
  ext x y
  by_cases h : x = i
  · subst x
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ hij,
      transvection_mul_apply_of_ne _ _ _ _ hij.symm]
    by_cases h₁ : y = i <;> by_cases h₂ : y = j <;>
      simp [transvection,h₁,h₂,hij,hij.symm,hc,
        eq_comm (a := i) (b := y),eq_comm (a := j) (b := y)]
  by_cases h' : x = j
  · subst x
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ hij,
      transvection_mul_apply_of_ne _ _ _ _ hij.symm]
    by_cases h₁ : y = i <;> by_cases h₂ : y = j <;>
      simp [transvection,h₁,h₂,hij,hij.symm,hc,
        eq_comm (a := i) (b := y),eq_comm (a := j) (b := y)]
  simp only [transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h']
  simp [transvection,diagonal_apply,h,h',Ne.symm h]
  exact Matrix.one_apply.symm

variable [Nontrivial (Fin n)]

lemma special_extends (A : SpecialLinearGroup (Fin n) ℝ) : Extends (operator A.val) := by
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun B : SpecialLinearGroup (Fin n) ℝ => Extends (operator B.val)) A ?_ ?_ ?_
  · intro i j hij c hc
    rw [SpecialLinearGroup.diag2n_coe,diagonal_factors hij hc]
    exact op_extends_mul (transvection_extends hij c)
      (op_extends_mul (transvection_extends hij.symm (-c⁻¹))
      (op_extends_mul (transvection_extends hij c)
      (op_extends_mul (transvection_extends hij (-1))
      (op_extends_mul (transvection_extends hij.symm 1) (transvection_extends hij (-1))))))
  · exact fun _ _ h c => transvection_extends h c
  · exact fun _ _ h k => op_extends_mul h k

lemma positive_extends {A : Mat} (hA : 0 < A.det) : Extends (operator A) := by
  let B : SpecialLinearGroup (Fin n) ℝ :=
    ⟨A * stretch n A.det⁻¹, by simp [det_mul,hA.ne']⟩
  have he : B.val * stretch n A.det = A := by
    rw [show B.val = A * stretch n A.det⁻¹ from rfl,mul_assoc]
    have h : stretch n A.det⁻¹ * stretch n A.det = 1 := by
      rw [stretch,stretch,diagonal_mul_diagonal]
      convert! (diagonal_one (n := Fin n) (α := ℝ)) using 2
      funext i
      split <;> simp [hA.ne']
    rw [h,mul_one]
  exact he ▸ op_extends_mul (special_extends B) (stretch_extends hA)

theorem linear_extends (A : E n →L[ℝ] E n) (h : 0 < LinearMap.det A.toLinearMap) :
    Extends A := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B := (LinearMap.toMatrixAlgEquiv b) A.toLinearMap
  have hb : 0 < B.det := by
    change 0 < (LinearMap.toMatrix b b A.toLinearMap).det
    rwa [LinearMap.det_toMatrix]
  have he : operator B = A := by
    unfold operator B b
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact he ▸ positive_extends hb

end TwoLink.External.Polar.Disk

namespace TwoLink.External.Polar

/-- Every orientation preserving chart on a neighborhood of the closed
half-ball extends, after a slight restriction, relative to the outer collar. -/
theorem relativeDisk : RelativeDisk :=
  Disk.relative_of_linear Disk.linear_extends

/-- The relative disk hypothesis has been discharged. -/
theorem roundPosition_of_commonBall (ball : CommonBall) : RoundPosition :=
  roundPosition ball relativeDisk

end TwoLink.External.Polar
