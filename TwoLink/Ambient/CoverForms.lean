module

public import TwoLink.Ambient.Forms
public import TwoLink.Ambient.Deck

/-!
# Pullback to a covering and periods

All geometric input is scalar. The matrix version is built entry by entry,
including both exactness in degree one and the based period formula.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

open PowerSeries

variable {R S K G : Type} [Ring R] [Ring S] [Ring K] [Group G]
    {C : Calculus R} {D : Calculus S} {T : D.Primitives K} {E : Deck T G}
    {m : ℕ} {μ : Fin m → G} {per : Fin m → R →+ K}

/-- The lift of a marked loop ends at the corresponding deck translate.
This formula is the fundamental theorem of calculus along that lift. -/
structure PeriodCover (C : Calculus R) {D : Calculus S} {T : D.Primitives K}
    (E : Deck T G) (μ : Fin m → G) (per : Fin m → R →+ K) where
  pull : R →+* S
  deriv : ∀ x, D.d (pull x) = pull (C.d x)
  grade : ∀ x ∈ C.grade 1, pull x ∈ D.grade 1
  invariant : ∀ g x, E.shift g (pull x) = pull x
  period : ∀ i x, x ∈ C.grade 1 → C.d x = 0 →
    ∀ y ∈ D.grade 0, D.d y = pull x → T.eval (E.shift (μ i) y) - T.eval y = per i x

def Primitives.matrix (T : D.Primitives K) (N : ℕ) :
    (D.matrix N).Primitives (Square K N) where
  eval := T.eval.mapMatrix
  const := T.const.mapMatrix
  split x := Matrix.ext fun i j => T.split (x i j)
  grade_const x i j := T.grade_const (x i j)
  d_const x := Matrix.ext fun i j => T.d_const (x i j)
  leibniz₀ {b x y} hx hy := by
    apply Matrix.ext
    intro i j
    change D.d ((x*y) i j) = _
    rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => T.leibniz₀ (hx i k) (hy k j)
  connected x hx hd := Matrix.ext fun i j =>
    T.connected _ (hx i j) (congrArg (fun a : Square S N => a i j) hd)
  primitive x hx hd := by
    have he (i j : Fin N) := T.primitive _ (hx i j)
      (congrArg (fun a : Square S N => a i j) hd)
    choose y hy dy using he
    exact ⟨Matrix.of y,hy,Matrix.ext dy⟩

def Deck.matrix (E : Deck T G) (N : ℕ) : Deck (T.matrix N) G where
  shift g := (E.shift g).mapMatrix
  one x := Matrix.ext fun i j => E.one (x i j)
  mul g h x := Matrix.ext fun i j => E.mul g h (x i j)
  deriv g x := Matrix.ext fun i j => E.deriv g (x i j)
  grade g _x hx i j := E.grade g _ (hx i j)
  fixed g x := Matrix.ext fun i j => E.fixed g (x i j)

namespace PeriodCover

variable (P : PeriodCover C E μ per)

def matrix (N : ℕ) : PeriodCover (C.matrix N) (E.matrix N) μ
    (fun i => (per i).mapMatrix) where
  pull := P.pull.mapMatrix
  deriv x := Matrix.ext fun i j => P.deriv (x i j)
  grade _x hx i j := P.grade _ (hx i j)
  invariant g x := Matrix.ext fun i j => P.invariant g (x i j)
  period i _x hx hd _y hy dy := Matrix.ext fun a b =>
    P.period i _ (hx a b) (congrArg (fun M : Square R N => M a b) hd)
      _ (hy a b) (congrArg (fun M : Square S N => M a b) dy)

theorem pull_curvature (α : PowerSeries R) :
    D.curvature (PowerSeries.map P.pull α) = PowerSeries.map P.pull (C.curvature α) := by
  rw [curvature, curvature, map_deriv _ P.deriv, map_add, map_mul]

theorem pull_invariant (α : PowerSeries R) (g : G) :
    E.act g (PowerSeries.map P.pull α) = PowerSeries.map P.pull α := by
  apply PowerSeries.ext
  intro i
  rw [Deck.act_coeff,coeff_map,P.invariant]

/-- The linear term of dU = U A reads dU₁ = A₁ for U₀ = 1 and A₀ = 0. -/
theorem first_deriv {α U : PowerSeries S} {n : ℕ} (hn : 0 < n)
    (h₀ : Below α 1) (hU : T.Frame α n U) : D.d (coeff 1 U) = coeff 1 α := by
  have h := hU.solves 1 (by omega)
  rw [error,map_sub,coeff_D,lead_mul (Below.trivial U) h₀,hU.start,one_mul,sub_eq_zero] at h
  exact h

include P in
/-- The lifted frame realizes the given periods, including the sign. -/
theorem realize {α : PowerSeries R} {n : ℕ} {a : R} (hn : 0 < n)
    (ha : C.d a = 0) (h : C.Connection a n α) :
    ∃ J : Jet G K n, ∀ i, J.c (μ i) 1 = per i a := by
  let β := PowerSeries.map P.pull α
  have hp : D.Pure 1 β := by
    intro i
    rw [show β = PowerSeries.map P.pull α from rfl, coeff_map]
    exact P.grade _ (h.pure i)
  have h₀ : Below β 1 := h.starts.map P.pull
  have hf : Below (D.curvature β) (n+1) := by
    rw [show β = PowerSeries.map P.pull α from rfl, P.pull_curvature]
    exact h.flat.map _
  obtain ⟨U,hU⟩ := T.frame hp h₀ n hf
  refine ⟨E.jet hU h₀ (P.pull_invariant α),fun i => ?_⟩
  have he : T.eval (coeff 1 U) = 0 := by
    rw [← coeff_map, hU.base, coeff_one, ite_eq_right (by decide)]
  have hd := first_deriv hn h₀ hU
  change D.d (coeff 1 U) = coeff 1 (PowerSeries.map P.pull α) at hd
  rw [coeff_map,h.prescribed] at hd
  have h₁ : a ∈ C.grade 1 := h.prescribed ▸ h.pure 1
  have hi := P.period i a h₁ ha _ (hU.grade 1) hd
  rw [he,sub_zero] at hi
  exact (E.hol_coeff U (μ i) 1).trans hi

end PeriodCover

end TwoLink.Ambient.Calculus
