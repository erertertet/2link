module

public import TwoLink.Ambient.Flat

/-!
# Normalized parallel frames on a simply connected cover

For a flat connection to finite order, solve dU = U A to the same order.
The only integration needed is a primitive of a closed one-form on the
cover. We work with the right multiplication convention throughout.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

open PowerSeries

variable {R S : Type} [Ring R] [Ring S]

/-- Degree zero and degree one facts on a connected simply connected
cover. S is the coefficient ring, such as real N by N matrices. -/
structure Primitives (C : Calculus R) (S : Type) [Ring S] where
  eval : R →+* S
  const : S →+* R
  split : ∀ x, eval (const x) = x
  grade_const : ∀ x, const x ∈ C.grade 0
  d_const : ∀ x, C.d (const x) = 0
  leibniz₀ : ∀ {j x y}, x ∈ C.grade 0 → y ∈ C.grade j → C.d (x*y) = C.d x * y + x * C.d y
  connected : ∀ x ∈ C.grade 0, C.d x = 0 → const (eval x) = x
  primitive : ∀ x ∈ C.grade 1, C.d x = 0 → ∃ y ∈ C.grade 0, C.d y = x

variable {C : Calculus R} {α β U : PowerSeries R} {r : ℕ}

theorem Pure.sub (h : C.Pure r α) (k : C.Pure r β) : C.Pure r (α-β) := by
  intro n
  rw [map_sub]
  exact (C.grade r).sub_mem (h n) (k n)

theorem Below.trivial (α : PowerSeries R) : Below α 0 := fun i hi => by omega

theorem Below.weaken (h : Below α r) {k : ℕ} (hk : k ≤ r) : Below α k :=
  fun i hi => h i (lt_of_lt_of_le hi hk)

theorem Below.map (h : Below α r) (f : R →+* S) : Below (PowerSeries.map f α) r := by
  intro i hi
  rw [coeff_map,h i hi,map_zero]

theorem Below.sub (h : Below α r) (k : Below β r) : Below (α-β) r := by
  intro n hn
  rw [map_sub,h n hn,k n hn,sub_zero]

theorem Below.left (α : PowerSeries R) (h : Below β r) : Below (α*β) r :=
  (Below.trivial α |>.mul h).weaken (by omega)

def error (C : Calculus R) (U α : PowerSeries R) : PowerSeries R := C.D U - U * α

namespace Primitives

variable (T : C.Primitives S)

theorem normalize (x : R) (hx : x ∈ C.grade 1) (hd : C.d x = 0) :
    ∃ y ∈ C.grade 0, C.d y = x ∧ T.eval y = 0 := by
  obtain ⟨y,hy,he⟩ := T.primitive _ hx hd
  exact ⟨y - T.const (T.eval y),(C.grade _).sub_mem hy (T.grade_const _),
    by rw [map_sub,he,T.d_const,sub_zero],by rw [map_sub,T.split,sub_self]⟩

include T in
theorem leibniz {j : ℕ} (h : C.Pure 0 U) (k : C.Pure j α) :
    C.D (U*α) = C.D U * α + U * C.D α := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_D, map_add, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => T.leibniz₀ (h _) (k _)

include T in
theorem d_error (hu : C.Pure 0 U) (ha : C.Pure 1 α) :
    C.D (C.error U α) = -(C.error U α * α) - U * C.curvature α := by
  rw [error, map_sub, D_sq, T.leibniz hu ha, curvature, sub_mul, mul_add, mul_assoc]
  abel

/-- A normalized frame modulo powers of t. Its evaluation at the chosen
basepoint is exactly the identity as a formal series. -/
structure Frame (α : PowerSeries R) (n : ℕ) (U : PowerSeries R) : Prop where
  grade : C.Pure 0 U
  start : coeff 0 U = 1
  base : PowerSeries.map T.eval U = 1
  solves : Below (C.error U α) (n+1)

theorem initial (ha : Below α 1) : T.Frame α 0 1 := by
  have hg : (1 : R) ∈ C.grade 0 := by simpa only [map_one] using T.grade_const 1
  have hd : C.d 1 = 0 := by simpa only [map_one] using T.d_const 1
  refine ⟨?_,by simp, map_one _,?_⟩
  · intro n
    rw [coeff_one]
    split
    · exact hg
    · exact (C.grade 0).zero_mem
  · intro n hn
    obtain rfl : n = 0 := by omega
    rw [error,one_mul,map_sub,coeff_D,ha 0 (by decide), coeff_one,ite_eq_left rfl,hd,sub_zero]

theorem step (ha : C.Pure 1 α) (h₀ : Below α 1) {n : ℕ}
    (hf : Below (C.curvature α) (n+2)) (hu : T.Frame α n U) :
    ∃ V, T.Frame α (n+1) V := by
  let E := C.error U α
  have he : C.Pure 1 E := hu.grade.deriv.sub (hu.grade.mul ha)
  have hd : C.d (coeff (n+1) E) = 0 := by
    rw [← coeff_D, show E = C.error U α from rfl, T.d_error hu.grade ha, map_sub, map_neg,
      hu.solves.mul h₀ (n+1) (by omega), Below.left U hf (n+1) (by omega), neg_zero, sub_zero]
  obtain ⟨y,hy,dy,ey⟩ := T.normalize _ (he (n+1)) hd
  let b := monomial (n+1) y
  have hb : Below b (n+1) := below_monomial _ _
  have hg : C.Pure 0 b := by
    intro i
    rw [show b = _ from rfl, coeff_monomial]
    split
    · exact hy
    · exact (C.grade 0).zero_mem
  have eb : PowerSeries.map T.eval b = 0 := by
    apply PowerSeries.ext
    intro i
    simp only [b, coeff_map, coeff_monomial, map_zero]
    split <;> simp [ey]
  refine ⟨U-b,hu.grade.sub hg,?_,?_,?_⟩
  · rw [map_sub,hu.start,hb 0 (by omega),sub_zero]
  · rw [map_sub,hu.base,eb,sub_zero]
  · intro i hi
    have e : C.error (U-b) α = E - C.D b + b * α := by
      dsimp only [E,error]
      rw [map_sub, sub_mul]
      abel
    rw [e,map_add,map_sub,coeff_D,hb.mul h₀ i hi,add_zero]
    by_cases h : i = n+1
    · subst i
      simp only [b,coeff_monomial,ite_true,dy,sub_self]
    · rw [hb i (by omega), map_zero, sub_zero]
      exact hu.solves i (by omega)

theorem frame (ha : C.Pure 1 α) (h₀ : Below α 1) (n : ℕ)
    (hf : Below (C.curvature α) (n+1)) : ∃ U, T.Frame α n U := by
  induction n with
  | zero => exact ⟨1,T.initial h₀⟩
  | succ n ih =>
    obtain ⟨U,hU⟩ := ih (hf.weaken (by omega))
    exact T.step ha h₀ hf hU

/-- A solution with zero initial value vanishes to the given order. -/
theorem uniqueness (h₀ : Below α 1) {n : ℕ} (hg : C.Pure 0 U)
    (he : PowerSeries.map T.eval U = 0) (hu : Below (C.error U α) n) : Below U n := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hz : Below U i := fun j hj => ih j hj (by omega)
    have hd := hu i hi
    rw [error, map_sub, coeff_D, hz.mul h₀ i (by omega), sub_zero] at hd
    have hb := congrArg (coeff i) he
    rw [coeff_map,map_zero] at hb
    rw [← T.connected _ (hg i) hd, hb, map_zero]

end Primitives
end TwoLink.Ambient.Calculus
