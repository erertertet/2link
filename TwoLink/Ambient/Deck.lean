module

public import TwoLink.Ambient.Gauge
public import TwoLink.Ambient.Jets

/-!
# Deck transformations give a truncated holonomy representation

Use the left deck action, so pullback is contravariant. For the normalized
frame U solving dU = U A, the pullback by g equals J(g) U to the
prescribed order. Applying the pullback by h proves J(gh) = J(g) J(h).
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

open PowerSeries

variable {R S G : Type} [Ring R] [Ring S] [Group G] {C : Calculus R} {T : C.Primitives S}

/-- Only the pullback action on forms on the cover is used. -/
structure Deck (T : C.Primitives S) (G : Type) [Group G] where
  shift : G → R →+* R
  one : ∀ x, shift 1 x = x
  mul : ∀ g h x, shift (g*h) x = shift h (shift g x)
  deriv : ∀ g x, C.d (shift g x) = shift g (C.d x)
  grade : ∀ g x, x ∈ C.grade 0 → shift g x ∈ C.grade 0
  fixed : ∀ g y, shift g (T.const y) = T.const y

theorem map_deriv {C' : Calculus S} (f : R →+* S) (h : ∀ x, C'.d (f x) = f (C.d x))
    (α : PowerSeries R) : C'.D (PowerSeries.map f α) = PowerSeries.map f (C.D α) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_D, coeff_map, h]

namespace Deck

variable (E : Deck T G) {U α : PowerSeries R} {n : ℕ}

def act (g : G) := PowerSeries.map (E.shift g)

@[simp] theorem act_coeff (g : G) (U : PowerSeries R) (n : ℕ) :
    coeff n (E.act g U) = E.shift g (coeff n U) := coeff_map _ _ _

theorem act_one (U : PowerSeries R) : E.act 1 U = U := by
  apply PowerSeries.ext
  intro i
  rw [act_coeff,E.one]

theorem act_mul (g h : G) (U : PowerSeries R) :
    E.act (g*h) U = E.act h (E.act g U) := by
  apply PowerSeries.ext
  intro i
  rw [act_coeff,act_coeff,act_coeff,E.mul]

def hol (U : PowerSeries R) (g : G) : PowerSeries S := PowerSeries.map T.eval (E.act g U)

@[simp] theorem hol_coeff (U : PowerSeries R) (g : G) (n : ℕ) :
    coeff n (E.hol U g) = T.eval (E.shift g (coeff n U)) := by
  rw [hol, coeff_map, act_coeff]

theorem hol_zero (hU : T.Frame α n U) (g : G) : coeff 0 (E.hol U g) = 1 := by
  rw [hol_coeff,hU.start,map_one,map_one]

theorem hol_one (hU : T.Frame α n U) : E.hol U 1 = 1 := by rw [hol,act_one,hU.base]

theorem eval_const (T : C.Primitives S) (b : PowerSeries S) :
    PowerSeries.map T.eval (PowerSeries.map T.const b) = b := by
  apply PowerSeries.ext
  intro i
  rw [coeff_map,coeff_map,T.split]

theorem const_pure (T : C.Primitives S) (b : PowerSeries S) :
    C.Pure 0 (PowerSeries.map T.const b) := by
  intro i
  rw [coeff_map]
  exact T.grade_const _

theorem const_frame (hU : T.Frame α n U) (b : PowerSeries S) :
    Below (C.error (PowerSeries.map T.const b * U) α) (n+1) := by
  have hd : C.D (PowerSeries.map T.const b) = 0 := by
    apply PowerSeries.ext
    intro i
    rw [coeff_D, coeff_map,T.d_const, map_zero]
  rw [error, T.leibniz (const_pure _ _) hU.grade, hd, zero_mul, zero_add,
    mul_assoc, ← mul_sub]
  exact Below.left _ hU.solves

theorem shift_frame (hU : T.Frame α n U) (g : G) (hα : E.act g α = α) :
    Below (C.error (E.act g U) α) (n+1) := by
  have h := hU.solves.map (E.shift g)
  change Below (E.act g (C.error U α)) _ at h
  rw [error,map_sub,map_mul,hα] at h
  rw [error, show C.D (E.act g U) = E.act g (C.D U) from map_deriv _ (E.deriv g) _]
  exact h

/-- Equivariance through order n follows from uniqueness of the initial
value problem for the *difference* of the two frames. -/
theorem equivariance (hU : T.Frame α n U) (h₀ : Below α 1)
    (g : G) (hα : E.act g α = α) :
    Below (E.act g U - PowerSeries.map T.const (E.hol U g) * U) (n+1) := by
  apply T.uniqueness h₀
  · have hg : C.Pure 0 (E.act g U) := by
      intro i
      rw [act_coeff]
      exact E.grade _ _ (hU.grade _)
    exact hg.sub ((const_pure _ _).mul hU.grade)
  · rw [map_sub,map_mul,eval_const,hU.base,mul_one]
    exact sub_self _
  · have e (x y : PowerSeries R) : C.error (x-y) α = C.error x α - C.error y α := by
      simp only [error,map_sub,sub_mul]
      abel
    rw [e]
    exact (E.shift_frame hU g hα).sub (const_frame hU _)

theorem hol_mul (hU : T.Frame α n U) (h₀ : Below α 1) (hα : ∀ g, E.act g α = α)
    (g h : G) (k : ℕ) (hk : k ≤ n) :
    coeff k (E.hol U (g*h)) = coeff k (E.hol U g * E.hol U h) := by
  have hf : E.act h (PowerSeries.map T.const (E.hol U g)) =
      PowerSeries.map T.const (E.hol U g) := by
    apply PowerSeries.ext
    intro i
    rw [act_coeff,coeff_map,E.fixed]
  have e := ((E.equivariance hU h₀ g (hα g)).map (E.shift h)).map T.eval
  change Below (PowerSeries.map T.eval (E.act h _)) _ at e
  rw [map_sub,map_mul,hf, ← act_mul, map_sub, map_mul, eval_const] at e
  have v := e k (by omega)
  rw [map_sub, sub_eq_zero] at v
  exact v

/-- Extract the finite jet without assuming the existence of a
representation into an infinite formal-series group. -/
def jet (hU : T.Frame α n U) (h₀ : Below α 1) (hα : ∀ g, E.act g α = α) : Jet G S n where
  c g k := coeff k (E.hol U g)
  zero := E.hol_zero hU
  one k _ := by rw [E.hol_one hU,coeff_one,ite_eq_right k.succ_ne_zero]
  mul g h k hk := by
    rw [E.hol_mul hU h₀ hα g h _ hk, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff (i+1) (E.hol U g) * coeff j (E.hol U h)) k,
      Finset.sum_range_succ]
    simp only [Nat.sub_self,E.hol_zero hU,one_mul,mul_one]
    abel

end Deck
end TwoLink.Ambient.Calculus
