module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Unitriangular groups for a finite set with a height function

Equal heights are allowed. A matrix of degree n lowers height by at least n.
Strictly lowering matrices are nilpotent and the corresponding group 1 + A
is nilpotent. The bounds are independent of the coefficient ring.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Triangular

open scoped commutatorElement
variable {X R : Type} [Fintype X] [DecidableEq X] [Ring R] {d : X → ℕ}

def Low (d : X → ℕ) (n : ℕ) (A : Matrix X X R) : Prop :=
  ∀ i j, d j < d i + n → A i j = 0

namespace Low

variable {n m : ℕ} {A B : Matrix X X R}

omit [Fintype X] [DecidableEq X] in
lemma mono (h : Low d n A) (e : m ≤ n) : Low d m A :=
  fun i j hij => h i j (by omega)

omit [Fintype X] [DecidableEq X] in
lemma zero : Low d n (0 : Matrix X X R) := fun _ _ _ => rfl

omit [Fintype X] in
lemma one : Low d 0 (1 : Matrix X X R) := by
  intro i j h
  rw [Matrix.one_apply, ite_eq_right (show i ≠ j by rintro rfl; omega)]

omit [Fintype X] [DecidableEq X] in
lemma add (h : Low d n A) (k : Low d n B) : Low d n (A+B) := by
  intro i j e
  rw [Matrix.add_apply, h i j e, k i j e, add_zero]

omit [Fintype X] [DecidableEq X] in
lemma sub (h : Low d n A) (k : Low d n B) : Low d n (A-B) := by
  intro i j e
  rw [Matrix.sub_apply, h i j e, k i j e, sub_zero]

omit [DecidableEq X] in
lemma mul (h : Low d n A) (k : Low d m B) : Low d (n+m) (A*B) := by
  intro i j e
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : d t < d i + n
  · rw [h _ _ ht, zero_mul]
  · rw [k t j (by omega), mul_zero]

lemma pow (h : Low d n A) (k : ℕ) : Low d (k*n) (A^k) := by
  induction k with
  | zero => rw [zero_mul, pow_zero]; exact one
  | succ k ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

omit [DecidableEq X] in
lemma eq_zero (h : Low d n A) (hn : Finset.univ.sup d < n) : A = 0 := by
  ext i j
  have hj : d j ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ j)
  exact h i j (by omega)

lemma nilpotent (h : Low d 1 A) : IsNilpotent A := by
  exact ⟨Finset.univ.sup d + 1, (h.pow _).eq_zero (by simp)⟩

lemma val {u : (Matrix X X R)ˣ} (h : Low d n ((u : Matrix X X R) - 1)) :
    Low d 0 (u : Matrix X X R) := by
  simpa only [sub_add_cancel] using (h.mono (Nat.zero_le _)).add one

lemma mul_unit {u v : (Matrix X X R)ˣ} (h : Low d n ((u : Matrix X X R) - 1))
    (k : Low d n ((v : Matrix X X R) - 1)) : Low d n ((↑(u*v) : Matrix X X R) - 1) := by
  have hz := h.mul k.val
  rw [add_zero] at hz
  rw [Units.val_mul, show (u : Matrix X X R)*v - 1 =
    ((u : Matrix X X R)-1)*v + ((v : Matrix X X R)-1) by noncomm_ring]
  exact hz.add k

/-- Backward substitution, written as a terminating geometric series. -/
lemma inv_unit {u : (Matrix X X R)ˣ} (h : Low d (n+1) ((u : Matrix X X R) - 1)) :
    Low d (n+1) ((↑u⁻¹ : Matrix X X R) - 1) := by
  let A := (u : Matrix X X R) - 1
  let B := (↑u⁻¹ : Matrix X X R)
  have he : A * B = 1 - B := by
    change ((u : Matrix X X R) - 1) * (↑u⁻¹ : Matrix X X R) = _
    rw [sub_mul, Units.mul_inv, one_mul]
  obtain ⟨m,hm⟩ := (h.mono (by omega : 1 ≤ n+1)).nilpotent
  have down (l k : ℕ) (hk : 1 ≤ k) (hl : m ≤ k+l) : Low d (n+1) (A^k * B) := by
    induction l generalizing k with
    | zero =>
      have hz : A^k = 0 := pow_eq_zero_of_le (by omega : m ≤ k) hm
      rw [hz, zero_mul]
      exact zero
    | succ l ih =>
      have ha : Low d (n+1) (A^k) := (h.pow k).mono (Nat.le_mul_of_pos_left _ hk)
      have hk' : A^k * B = A^k - A^(k+1) * B := by
        rw [pow_succ, mul_assoc, he, mul_sub, mul_one, sub_sub_cancel]
      rw [hk']
      exact ha.sub (ih (k+1) (by omega) (by omega))
  have hd := down m 1 le_rfl (by omega)
  rw [pow_one, he] at hd
  simpa only [zero_sub, neg_sub] using (Low.zero.sub hd)

lemma comm {u v : (Matrix X X R)ˣ} (h : Low d n ((u : Matrix X X R) - 1))
    (k : Low d 1 ((v : Matrix X X R) - 1)) (hn : 1 ≤ n) :
    Low d (n+1) ((↑⁅u,v⁆ : Matrix X X R) - 1) := by
  have h' := Low.val (inv_unit (h.mono hn))
  have k' := Low.val (inv_unit k)
  have hdiff := (h.mul k).sub (show Low d (n+1) _ from Nat.add_comm 1 n ▸ k.mul h)
  have eq : ((u : Matrix X X R)-1)*((v : Matrix X X R)-1) -
      ((v : Matrix X X R)-1)*((u : Matrix X X R)-1) =
      (u : Matrix X X R)*v - (v : Matrix X X R)*u := by noncomm_ring
  rw [eq] at hdiff
  have hz := (hdiff.mul h').mul k'
  rw [add_zero, add_zero, sub_mul, sub_mul, mul_assoc (v : Matrix X X R) (u : Matrix X X R),
    Units.mul_inv, mul_one, Units.mul_inv] at hz
  exact hz

end Low

def level (d : X → ℕ) (R : Type) [Ring R] (n : ℕ) : Subgroup (Matrix X X R)ˣ where
  carrier := {u | Low d (n+1) ((u : Matrix X X R) - 1)}
  one_mem' := by
    change Low d (n+1) ((1 : Matrix X X R) - 1)
    rw [sub_self]
    exact Low.zero
  mul_mem' := fun h k => Low.mul_unit h k
  inv_mem' := fun h => Low.inv_unit h

abbrev UT (d : X → ℕ) (R : Type) [Ring R] := level d R 0

theorem lower_bound (d : X → ℕ) (R : Type) [Ring R] (n : ℕ) :
    (UT d R).lowerCentralSeries n ≤ level d R n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    exact Low.comm (ih hx) hy (Nat.succ_pos n)

instance nilpotent (d : X → ℕ) (R : Type) [Ring R] : Group.IsNilpotent (UT d R) := by
  apply (Subgroup.isNilpotent_iff_lowerCentralSeries _).mpr
  refine ⟨Finset.univ.sup d, eq_bot_iff.mpr ?_⟩
  intro u hu
  apply Units.ext
  exact sub_eq_zero.mp (Low.eq_zero (lower_bound d R _ hu) (Nat.lt_succ_self _))

/-- A strictly height-lowering matrix gives an element 1 + A. -/
def element (A : Matrix X X R) (ha : Low d 1 A) : UT d R :=
  ⟨ha.nilpotent.isUnit_one_add.unit, by
    change Low d 1 ((1 + A) - 1)
    rw [add_sub_cancel_left]
    exact ha⟩

end TwoLink.Algebra.Triangular
