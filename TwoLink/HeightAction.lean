module

public import TwoLink.TriangularP

/-!
# Linearizing a finite p-group action with integral matrices

Take the regular permutation module over the field with p elements,
written multiplicatively. Label a free integral generator by every
vector, even the zero vector. For each group element we lift its action
on generators by adding the single generator labelled by the difference.
The difference has smaller height in the wreath product's upper central
series. The lifts need not compose on the nose.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Triangular
open scoped commutatorElement
open Matrix

section Height

variable {L : Type} [Group L] [Group.IsNilpotent L]

lemma central_stage (g : L) : ∃ n, g ∈ Subgroup.upperCentralSeries L n :=
  ⟨Group.nilpotencyClass L, by rw [Subgroup.upperCentralSeries_nilpotencyClass]; trivial⟩

open Classical in
def height (g : L) := Nat.find (central_stage g)

lemma lower_height (x y : L) (h : ⁅y,x⁆ ≠ 1) : height ⁅y,x⁆ < height x := by
  classical
  have hx : x ∈ Subgroup.upperCentralSeries L (height x) := Nat.find_spec (central_stage x)
  cases he : height x with
  | zero =>
    rw [he, Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hx
    apply (h _).elim
    simp [hx, commutatorElement_def]
  | succ n =>
    rw [he] at hx
    have hh := (Subgroup.upperCentralSeries L n).inv_mem
      (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y)
    rw [commutatorElement_inv] at hh
    exact Nat.lt_succ_of_le (Nat.find_min' (central_stage _) hh)

end Height

namespace Regular

variable {Q K : Type} [Group Q] [CommGroup K]

def shift (q : Q) (v : Q → K) : Q → K := fun x => v (q⁻¹ * x)
def diff (q : Q) (v : Q → K) := shift q v / v

def embed (v : Q → K) : K ≀ᵣ Q := ⟨v,1⟩

lemma diff_eq_comm (q : Q) (v : Q → K) :
    embed (diff q v) = ⁅(RegularWreathProduct.inl q : K ≀ᵣ Q), embed v⁆ := by
  ext x
  · simp [commutatorElement_def, embed, diff, shift, div_eq_mul_inv]
  · simp [commutatorElement_def, embed]

variable [Group.IsNilpotent (K ≀ᵣ Q)]

def degree (v : Q → K) := height (embed v)

lemma degree_diff (q : Q) (v : Q → K) (h : diff q v ≠ 1) : degree (diff q v) < degree v := by
  rw [degree, diff_eq_comm]
  apply lower_height
  rw [← diff_eq_comm]
  exact fun he => h (congrArg RegularWreathProduct.left he)

variable [DecidableEq (Q → K)]

def correction (q : Q) : Matrix (Q → K) (Q → K) ℤ :=
  Matrix.of fun i j => if diff q j = 1 then 0 else (Pi.single (diff q j) 1 : (Q → K) → ℤ) i

lemma correction_low (q : Q) : Low degree 1 (correction (K := K) q) := by
  intro i j hij
  change (if diff q j = 1 then 0 else (Pi.single (diff q j) 1 : (Q → K) → ℤ) i) = 0
  split
  · rfl
  next h =>
    have hlt := degree_diff q j h
    rw [Pi.single_apply, ite_eq_right (show i ≠ diff q j by rintro rfl; omega)]

variable [Fintype (Q → K)]

def lift (q : Q) : UT (degree (K := K) (Q := Q)) ℤ := element _ (correction_low q)

def eval (z : (Q → K) → ℤ) : Q → K := ∏ v, v ^ (z v)

omit [Group Q] [DecidableEq (Q → K)] [Group.IsNilpotent (K ≀ᵣ Q)] in
lemma eval_add (x y : (Q → K) → ℤ) : eval (x+y) = eval x * eval y := by
  simp only [eval, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

omit [Group Q] [Group.IsNilpotent (K ≀ᵣ Q)] in
lemma eval_single (v : Q → K) : eval (Pi.single v 1) = v := by
  rw [eval, Finset.prod_eq_single v]
  · rw [Pi.single_eq_same, zpow_one]
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw, zpow_zero]
  · simp

lemma eval_col (q : Q) (v : Q → K) : eval ((value (lift q)).col v) = shift q v := by
  have he : (value (lift (K := K) q)).col v =
      Pi.single v 1 + if diff q v = 1 then 0 else Pi.single (diff q v) 1 := by
    funext i
    by_cases h : diff q v = 1 <;>
      simp [lift, correction, Matrix.col, Matrix.one_apply, Pi.single_apply, h]
  rw [he, eval_add, eval_single]
  split
  next h =>
    have h' := div_eq_one.mp h
    simp [eval, h']
  next h =>
    rw [eval_single, diff, mul_div_cancel]

omit [Group Q] [Group.IsNilpotent (K ≀ᵣ Q)] [DecidableEq (Q → K)] in
lemma eval_mul (A : Matrix (Q → K) (Q → K) ℤ) (z : (Q → K) → ℤ) :
    eval (A *ᵥ z) = ∏ i, eval (A.col i) ^ z i := by
  have aux (a : Q → K) (f : (Q → K) → ℤ) (S : Finset (Q → K)) :
      a ^ (∑ j ∈ S, f j) = ∏ j ∈ S, a ^ (f j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
  simp only [eval, mulVec, dotProduct, aux, zpow_mul, ← Finset.prod_zpow]
  exact Finset.prod_comm

lemma eval_lift (q : Q) (z : (Q → K) → ℤ) :
    eval (value (lift q) *ᵥ z) = shift q (eval z) := by
  rw [eval_mul]
  simp only [eval_col]
  funext x
  simp only [Finset.prod_apply, Pi.pow_apply, shift, eval]

end Regular
end TwoLink.Algebra.Triangular
