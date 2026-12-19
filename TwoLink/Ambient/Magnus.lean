module

public import TwoLink.Ambient.NilTest

/-!
# Coefficients of the integral Magnus expansion

Left multiplication by a generator acts by multiplying the series by
1 + Xᵢ on the left. We construct each coefficient in ℤ by integrating a
difference equation on the free group. No choice of reduced words is needed.
The classical dimension theorem is isolated at the end as a proposition.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Magnus

open TwoLink.Algebra

variable {I A : Type} [AddCommGroup A]

/-- Forward difference in the i-th generator. -/
def diff (i : I) (f : FreeGroup I → A) (g : FreeGroup I) : A :=
  f (FreeGroup.of i * g) - f g

/-- Differences and the value at the identity determine a function. -/
theorem diff_ext {f g : FreeGroup I → A} (h₁ : f 1 = g 1)
    (h : ∀ i, diff i f = diff i g) : f = g := by
  have step (i : I) (x : FreeGroup I) : f (FreeGroup.of i * x) = g (FreeGroup.of i * x) ↔
      f x = g x := by
    have e := congrFun (h i) x
    change f _ - f x = g _ - g x at e
    constructor
    · intro a
      rw [a] at e
      exact sub_right_injective e
    · intro a
      rw [a] at e
      exact sub_left_injective e
  have prop (y : FreeGroup I) : ∀ x, f x = g x → f (y*x) = g (y*x) := by
    induction y using FreeGroup.induction_on with
    | one => simp
    | of i => exact fun x => (step i x).mpr
    | inv_of i _ =>
      intro x hx
      apply (step i _).mp
      rwa [mul_inv_cancel_left]
    | mul a b ha hb =>
      intro x hx
      rw [mul_assoc]
      exact ha _ (hb x hx)
  funext x
  simpa using prop x 1 h₁

def move (b : I → FreeGroup I → ℤ) (i : I) : Equiv.Perm (FreeGroup I × ℤ) where
  toFun p := (FreeGroup.of i * p.1, p.2 + b i p.1)
  invFun p := ((FreeGroup.of i)⁻¹ * p.1, p.2 - b i ((FreeGroup.of i)⁻¹ * p.1))
  left_inv p := by simp
  right_inv p := by simp

def primitive (b : I → FreeGroup I → ℤ) (x : FreeGroup I) : ℤ :=
  (FreeGroup.lift (move b) x (1,0)).2

private theorem projection (b : I → FreeGroup I → ℤ) (x : FreeGroup I) :
    ∀ p, (FreeGroup.lift (move b) x p).1 = x * p.1 := by
  induction x using FreeGroup.induction_on with
  | one => intro p; simp
  | of i => intro p; rw [FreeGroup.lift_apply_of]; rfl
  | inv_of i ih =>
    intro p
    have e := ih (FreeGroup.lift (move b) (FreeGroup.of i)⁻¹ p)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
    exact (eq_inv_mul_iff_mul_eq.mpr e.symm)
  | mul x y hx hy =>
    intro p
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_assoc]

private theorem diff_primitive (b : I → FreeGroup I → ℤ) (i : I) :
    diff i (primitive b) = b i := by
  funext x
  rw [diff, primitive, primitive, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of]
  change _ + b i (FreeGroup.lift (move b) x (1,0)).1 - _ = _
  rw [projection, mul_one, add_sub_cancel_left]

variable [DecidableEq I]

/-- Coefficient indexed by a list in left-to-right order, including the
constant coefficient at the empty word. -/
def coeff : List I → FreeGroup I → ℤ
  | [] => fun _ => 1
  | i :: w => primitive (fun j => if i = j then coeff w else 0)

@[simp] theorem coeff_nil (x : FreeGroup I) : coeff [] x = 1 := rfl

@[simp] theorem coeff_one (i : I) (w : List I) : coeff (i::w) 1 = 0 := by
  rw [coeff, primitive, map_one]
  rfl

theorem diff_coeff (i j : I) (w : List I) :
    diff j (coeff (i::w)) = if i = j then coeff w else 0 := by
  rw [coeff, diff_primitive]

theorem coeff_of_mul (i j : I) (w : List I) (x : FreeGroup I) :
    coeff (i::w) (FreeGroup.of j * x) = coeff (i::w) x +
      if i = j then coeff w x else 0 := by
  have e := congrFun (diff_coeff i j w) x
  rw [diff, ite_apply, Pi.zero_apply] at e
  rw [add_comm, ← e, sub_add_cancel]

/-- A coefficient specification for 1 + Xᵢ determines all coefficients,
including those of words containing negative exponents. -/
theorem unique (c : List I → FreeGroup I → ℤ)
    (h₀ : ∀ x, c [] x = 1) (h₁ : ∀ i w, c (i::w) 1 = 0)
    (hs : ∀ i j w x, c (i::w) (FreeGroup.of j * x) = c (i::w) x +
      if i = j then c w x else 0) : c = coeff := by
  funext w
  induction w with
  | nil => exact funext h₀
  | cons i w ih =>
    apply diff_ext (by rw [h₁, coeff_one])
    intro j
    rw [diff_coeff, ← ih]
    funext x
    rw [diff, hs, add_sub_cancel_left, ite_apply, Pi.zero_apply]

/-- The only direction of the free-group dimension theorem required for
the definite case. Index n detects the quotient by γ_(n+1). -/
def DimensionTheorem : Prop :=
  ∀ (m n : ℕ) (g : FreeGroup (Fin m)),
    (∀ w : List (Fin m), w.length ≤ n → coeff w g = coeff w 1) → g ∈ series _ n

end TwoLink.Ambient.Magnus
