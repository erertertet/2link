module

public import TwoLink.Ambient.Calculus

/-!
# Bianchi and trace identities for formal connections

The integral of tr(F ∧ F) is zero in every coefficient. We use Stokes
on A dA and A³ separately, so that no division in the ring of forms is needed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

open PowerSeries

variable {R : Type} [Ring R] (C : Calculus R)

def curvature (α : PowerSeries R) : PowerSeries R := C.D α + α*α

/-- All terms of order strictly below r vanish. -/
def Below (α : PowerSeries R) (r : ℕ) : Prop := ∀ n < r, coeff n α = 0

variable {C} {α β : PowerSeries R}

theorem Pure.curvature (h : C.Pure 1 α) : C.Pure 2 (C.curvature α) :=
  h.deriv.add (h.mul h)

theorem Anti.curvature (h : C.Anti α) (k : C.Pure 1 α) : C.Anti (C.curvature α) :=
  h.deriv.add (h.square k)

/-- The Bianchi identity with the convention F = dA + A ∧ A. -/
theorem bianchi (h : C.Pure 1 α) :
    C.D (C.curvature α) = C.curvature α * α - α * C.curvature α := by
  rw [curvature, map_add, D_sq, zero_add, h.leibniz h, add_mul, mul_add, mul_assoc]
  abel

theorem trace_d_sq (h : C.Pure 1 α) (n : ℕ) :
    C.value n (C.D α * C.D α) = 0 := by
  have he := C.value_D n (α * C.D α)
  rwa [h.leibniz h.deriv, D_sq, mul_zero, sub_zero] at he

theorem trace_fourth (h : C.Pure 1 α) (n : ℕ) :
    C.value n ((α*α)*(α*α)) = 0 := by
  have he := h.cycle (h.mul (h.mul h)) n
  simp only [mul_assoc] at he ⊢
  linarith

theorem trace_mixed (h : C.Pure 1 α) (n : ℕ) :
    C.value n (C.D α * (α*α)) = 0 ∧ C.value n ((α*α) * C.D α) = 0 := by
  have h₀ := C.value_D n (α*(α*α))
  rw [h.leibniz (h.mul h), h.leibniz h, mul_sub, map_sub, map_sub] at h₀
  have h₁ := h.cycle (h.deriv.mul h) n
  have h₂ := h.cycle (h.mul h.deriv) n
  simp only [mul_assoc] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

/-- Coefficientwise Chern-Weil cancellation on the trivial bundle. -/
theorem trace_curvature_sq (h : C.Pure 1 α) (n : ℕ) :
    C.value n (C.curvature α * C.curvature α) = 0 := by
  obtain ⟨ha,hb⟩ := trace_mixed h n
  rw [curvature, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    trace_d_sq h n, ha, hb, trace_fourth h n]
  simp

/-- The first possible nonzero coefficient of a product. -/
theorem lead_mul {i j : ℕ} (hα : Below α i) (hβ : Below β j) :
    coeff (i+j) (α*β) = coeff i α * coeff j β := by
  rw [coeff_mul, Finset.sum_eq_single (i,j)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi : p.1 < i
    · rw [hα _ hi, zero_mul]
    · have hj : p.2 < j := by
        by_contra! h
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [hβ _ hj, mul_zero]
  · simp

theorem Below.mul {i j : ℕ} (hα : Below α i) (hβ : Below β j) : Below (α*β) (i+j) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  by_cases hi : p.1 < i
  · rw [hα _ hi, zero_mul]
  · rw [hβ p.2 (by omega), mul_zero]

/-- The first curvature obstruction is closed. -/
theorem leading_closed (h : C.Pure 1 α) (h₀ : Below α 1) {r : ℕ}
    (hf : Below (C.curvature α) r) : C.d (coeff r (C.curvature α)) = 0 := by
  rw [← coeff_D, bianchi h, map_sub, hf.mul h₀ r (by omega),
    h₀.mul hf r (by omega), sub_zero]

/-- The square of the leading obstruction has zero trace integral. -/
theorem leading_trace (h : C.Pure 1 α) {r : ℕ} (hf : Below (C.curvature α) r) :
    C.integral (coeff r (C.curvature α) * coeff r (C.curvature α)) = 0 := by
  rw [← lead_mul hf hf]
  exact trace_curvature_sq h (r+r)

end TwoLink.Ambient.Calculus
