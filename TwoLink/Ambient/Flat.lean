module

public import TwoLink.Ambient.Curvature

/-!
# Constructing a connection to any prescribed order

The induction takes place in actual formal power series. Its input is an
exactness criterion for closed skew two-forms. It changes no lower coefficient.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

open PowerSeries

variable {R : Type} [Ring R] (C : Calculus R)

/-- Exactness criterion on the matrix-valued complex. Derived from scalar
definiteness and de Rham theory in TwoLink.Ambient.Forms. -/
def ExactTrace : Prop :=
  ∀ x ∈ C.grade 2, C.adj x = -x → C.d x = 0 → C.integral (x*x) = 0 →
    ∃ y ∈ C.grade 1, C.adj y = -y ∧ C.d y = -x

structure Connection (a : R) (n : ℕ) (α : PowerSeries R) : Prop where
  pure : C.Pure 1 α
  anti : C.Anti α
  starts : Below α 1
  prescribed : coeff 1 α = a
  flat : Below (C.curvature α) (n+1)

variable {C} {a y : R} {n : ℕ} {α : PowerSeries R}

theorem pure_monomial (hy : y ∈ C.grade 1) (r : ℕ) : C.Pure 1 (monomial r y) := by
  intro i
  rw [coeff_monomial]
  split
  · exact hy
  · exact (C.grade 1).zero_mem

theorem anti_monomial (hy : C.adj y = -y) (r : ℕ) : C.Anti (monomial r y) := by
  intro i
  rw [coeff_monomial]
  split
  · exact hy
  · simp

theorem below_monomial (r : ℕ) (y : R) : Below (monomial r y) r := by
  intro i hi
  rw [coeff_monomial, ite_eq_right hi.ne]

theorem first (ha : a ∈ C.grade 1) (hs : C.adj a = -a) (hd : C.d a = 0) :
    C.Connection a 1 (monomial 1 a) := by
  refine ⟨pure_monomial ha 1,anti_monomial hs 1,below_monomial _ _,by simp,?_⟩
  intro i hi
  have h := below_monomial 1 a
  rw [curvature, map_add, h.mul h i hi, add_zero, coeff_D, coeff_monomial]
  split <;> simp [hd]

/-- Through degree r only the linear term of a correction in degree r
can affect the curvature. -/
theorem correction (C : Calculus R) (h : Below α 1) {r : ℕ} (hr : 0 < r) (y : R)
    (i : ℕ) (hi : i ≤ r) :
    coeff i (C.curvature (α + monomial r y)) =
      coeff i (C.curvature α) + C.d (coeff i (monomial r y)) := by
  have k := below_monomial r y
  rw [curvature, curvature, map_add, add_mul, mul_add, mul_add]
  simp only [map_add, h.mul k i (by omega), k.mul h i (by omega), k.mul k i (by omega), coeff_D]
  abel

theorem Connection.step (h : C.Connection a n α) (hn : 0 < n)
    (ob : C.ExactTrace) : ∃ β, C.Connection a (n+1) β ∧
      ∀ i ≤ n, coeff i β = coeff i α := by
  obtain ⟨y,hy,hs,hd⟩ := ob _ (h.pure.curvature (n+1))
    (h.anti.curvature h.pure _) (leading_closed h.pure h.starts h.flat)
    (leading_trace h.pure h.flat)
  have same (i : ℕ) (hi : i ≤ n) :
      coeff i (α + monomial (n+1) y) = coeff i α := by
    rw [map_add, below_monomial (n+1) y i (by omega), add_zero]
  refine ⟨_,⟨h.pure.add (pure_monomial hy _), h.anti.add (anti_monomial hs _),?_,
    (same 1 hn).trans h.prescribed,?_⟩,same⟩
  · intro i hi
    exact (same i (by omega)).trans (h.starts i hi)
  · intro i hi
    rw [correction C h.starts (by omega) y i (by omega), coeff_monomial]
    split
    · next e => rw [e, hd, add_neg_cancel]
    · next e => rw [h.flat i (by omega), map_zero, add_zero]

/-- Existence of flat truncations with an unaltered linear term. -/
theorem solve (ob : C.ExactTrace) (ha : a ∈ C.grade 1) (hs : C.adj a = -a)
    (hd : C.d a = 0) (n : ℕ) (hn : 0 < n) : ∃ α, C.Connection a n α := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨_,first ha hs hd⟩
    · obtain ⟨α,hα⟩ := ih (by omega)
      obtain ⟨β,hβ,_⟩ := hα.step (by omega) ob
      exact ⟨β,hβ⟩

end TwoLink.Ambient.Calculus
