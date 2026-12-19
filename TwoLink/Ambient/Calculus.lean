module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# The part of the differential form calculus used in the curvature argument

The ring is the total algebra of forms, possibly with matrix coefficients.
The integration functional is the degree-four trace integral. Only the
Leibniz rule with a degree-one first factor and cyclicity in degrees (1,3)
are needed. All identities for formal series are proved coefficientwise.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open PowerSeries

structure Calculus (R : Type) [Ring R] where
  grade : ℕ → AddSubgroup R
  d : R →+ R
  adj : R →+ R
  integral : R →+ ℝ
  dd : ∀ x, d (d x) = 0
  dgrade : ∀ {k x}, x ∈ grade k → d x ∈ grade (k+1)
  wedge : ∀ {i j x y}, x ∈ grade i → y ∈ grade j → x*y ∈ grade (i+j)
  leibniz : ∀ {j x y}, x ∈ grade 1 → y ∈ grade j → d (x*y) = d x * y - x * d y
  adj_d : ∀ x, adj (d x) = d (adj x)
  adj_wedge : ∀ {x y}, x ∈ grade 1 → y ∈ grade 1 → adj (x*y) = -(adj y * adj x)
  stokes : ∀ x, integral (d x) = 0
  cyclic : ∀ {x y}, x ∈ grade 1 → y ∈ grade 3 → integral (x*y) = -integral (y*x)

namespace Calculus

variable {R : Type} [Ring R] (C : Calculus R)

def Pure (i : ℕ) (α : PowerSeries R) : Prop := ∀ n, coeff n α ∈ C.grade i

def Anti (α : PowerSeries R) : Prop := ∀ n, C.adj (coeff n α) = -coeff n α

def D : PowerSeries R →+ PowerSeries R where
  toFun α := PowerSeries.mk fun n => C.d (coeff n α)
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' x y := by apply PowerSeries.ext; intro n; simp

@[simp] theorem coeff_D (n : ℕ) (α : PowerSeries R) :
    coeff n (C.D α) = C.d (coeff n α) := coeff_mk n (fun k => C.d (coeff k α))

theorem D_sq (α : PowerSeries R) : C.D (C.D α) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [C.dd]

/-- The n-th trace integral is taken only after coefficient extraction. -/
def value (n : ℕ) : PowerSeries R →+ ℝ :=
  C.integral.comp (coeff n).toAddMonoidHom

theorem value_apply (n : ℕ) (α : PowerSeries R) : C.value n α = C.integral (coeff n α) := rfl

@[simp] theorem value_D (n : ℕ) (α : PowerSeries R) : C.value n (C.D α) = 0 := by
  rw [value_apply, coeff_D, C.stokes]

variable {C} {i j : ℕ} {α β : PowerSeries R}

theorem Pure.add (h : C.Pure i α) (k : C.Pure i β) : C.Pure i (α+β) := by
  intro n
  rw [map_add]
  exact (C.grade i).add_mem (h n) (k n)

theorem Pure.mul (h : C.Pure i α) (k : C.Pure j β) : C.Pure (i+j) (α*β) := by
  intro n
  rw [coeff_mul]
  exact (C.grade _).sum_mem fun _ _ => C.wedge (h _) (k _)

theorem Pure.deriv (h : C.Pure i α) : C.Pure (i+1) (C.D α) := by
  intro n
  rw [coeff_D]
  exact C.dgrade (h _)

theorem Pure.leibniz (h : C.Pure 1 α) (k : C.Pure j β) :
    C.D (α*β) = C.D α * β - α * C.D β := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_D, map_sub, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => C.leibniz (h _) (k _)

private theorem flip_sum {A : Type} [AddCommMonoid A] (n : ℕ) (f g : ℕ × ℕ → A)
    (he : ∀ p, f p = g p.swap) :
    ∑ p ∈ Finset.antidiagonal n, f p = ∑ p ∈ Finset.antidiagonal n, g p := by
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap, add_comm] using hp
  · intro p hp
    simpa only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap, add_comm] using hp
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun p _ => he p

theorem Pure.cycle (h : C.Pure 1 α) (k : C.Pure 3 β) (n : ℕ) :
    C.value n (α*β) = -C.value n (β*α) := by
  simp only [value_apply, coeff_mul, map_sum, ← Finset.sum_neg_distrib]
  exact flip_sum n _ _ fun p => C.cyclic (h p.1) (k p.2)

theorem Anti.add (h : C.Anti α) (k : C.Anti β) : C.Anti (α+β) := by
  intro n
  rw [map_add,map_add,h,k,neg_add]

theorem Anti.deriv (h : C.Anti α) : C.Anti (C.D α) := by
  intro n
  rw [coeff_D, C.adj_d, h, map_neg]

theorem Anti.square (h : C.Anti α) (k : C.Pure 1 α) : C.Anti (α*α) := by
  intro n
  simp only [coeff_mul, map_sum, ← Finset.sum_neg_distrib]
  apply flip_sum
  intro p
  rw [C.adj_wedge (k _) (k _), h, h, neg_mul_neg]
  rfl

end Calculus
end TwoLink.Ambient
