module

public import TwoLink.Ambient.Taylor

/-!
# Truncated holonomy and the lower central series

A jet is specified by its actual coefficients, with the truncated
multiplication law. Coefficients above the truncation are unused. The
two arguments below apply to arbitrary, possibly noncommutative, rings.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra Magnus

/-- A representation with constant coefficient one, modulo t^(n+1).
The two endpoints of the convolution sum are written separately. -/
structure Jet (G R : Type) [Group G] [Ring R] (n : ℕ) where
  c : G → ℕ → R
  zero : ∀ x, c x 0 = 1
  one : ∀ k, k < n → c 1 (k+1) = 0
  mul : ∀ (x y : G) (k), k < n → c (x*y) (k+1) = c x (k+1) + c y (k+1) +
    ∑ j ∈ Finset.range k, c x (j+1) * c y (k-j)

namespace Jet

variable {G R : Type} [Group G] [Ring R] {n : ℕ} (J : Jet G R n)

/-- Two jets agree through coefficient k. -/
def Agree (k : ℕ) (x y : G) : Prop := ∀ i ≤ k, J.c x i = J.c y i

theorem agree_mul {k : ℕ} (hk : k ≤ n) {x y z t : G}
    (hx : J.Agree k x y) (hz : J.Agree k z t) : J.Agree k (x*z) (y*t) := by
  intro i hi
  cases i with
  | zero => rw [J.zero, J.zero]
  | succ i =>
    rw [J.mul _ _ _ (by omega), J.mul _ _ _ (by omega), hx _ hi, hz _ hi]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [hx _ (by omega),hz _ (by omega)]

def kernel (k : ℕ) (hk : k ≤ n) : Subgroup G where
  carrier := {x | J.Agree k x 1}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy := by
    change J.Agree k (x*y) 1
    simpa only [one_mul] using J.agree_mul hk hx hy
  inv_mem' {x} hx := by
    have he := J.agree_mul hk (x := x) (y := 1) hx (z := x⁻¹) (t := x⁻¹) (fun _ _ => rfl)
    rw [mul_inv_cancel, one_mul] at he
    exact fun i hi => (he i hi).symm

theorem vanishes {k : ℕ} {x : G} (h : J.Agree k x 1)
    (i : ℕ) (hi : 0 < i) (hk : i ≤ k) (hn : k ≤ n) : J.c x i = 0 := by
  cases i with
  | zero => omega
  | succ i => rw [h _ hk, J.one _ (by omega)]

/-- If x starts in degree k+1, then xy and yx agree through degree k+1. -/
theorem swap {k : ℕ} (hk : k < n) {x : G} (hx : J.Agree k x 1) (y : G) :
    J.Agree (k+1) (x*y) (y*x) := by
  intro i hi
  cases i with
  | zero => rw [J.zero, J.zero]
  | succ i =>
    rw [J.mul _ _ _ (by omega), J.mul _ _ _ (by omega)]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_comm (J.c x (i+1))]
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [J.vanishes hx (i-j) (by omega) (by omega) hk.le, mul_zero]
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [J.vanishes hx (j+1) (by omega) (by omega) hk.le, zero_mul]

/-- Commutators raise filtration degree. -/
theorem lower (k : ℕ) (hk : k ≤ n) : series G k ≤ J.kernel k hk := by
  induction k with
  | zero =>
    intro x _ i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [J.zero, J.zero]
  | succ k ih =>
    rw [series, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y _
    have hxy := J.swap hk (ih (by omega) hx) y
    have he := J.agree_mul hk hxy (z := (y*x)⁻¹) (t := (y*x)⁻¹) (fun _ _ => rfl)
    rw [mul_inv_cancel, mul_inv_rev, ← mul_assoc] at he
    exact he

theorem kills {g : G} (hg : g ∈ series G n) {k : ℕ} (hk : k ≤ n) :
    J.c g k = J.c 1 k := J.lower n le_rfl hg k hk

variable {I : Type} (μ : I → G)

/-- Coefficients after pullback to a free group. -/
def word (k : ℕ) (g : FreeGroup I) : R := J.c (FreeGroup.lift μ g) k

theorem word_zero : J.word μ 0 = fun _ => 1 := funext fun _ => J.zero _

/-- A difference removes at least one power of t. -/
theorem diff_word (i : I) (k : ℕ) (hk : k < n) :
    diff i (J.word μ (k+1)) =
      ∑ j ∈ Finset.range (k+1), (AddMonoidHom.mulLeft (J.c (μ i) (j+1))) ∘
        J.word μ (k-j) := by
  funext g
  simp only [diff, word, map_mul, FreeGroup.lift_apply_of, J.mul _ _ _ hk,
    Finset.sum_apply, Function.comp_apply, show ∀ a b : R, AddMonoidHom.mulLeft a b = a*b from fun _ _ => rfl]
  rw [Finset.sum_range_succ, Nat.sub_self, J.zero, mul_one]
  abel

theorem iter_high (a : List I) (k : ℕ) (hk : k ≤ n) (ha : k < a.length) :
    iter a (J.word μ k) = 0 := by
  induction a generalizing k with
  | nil => simp at ha
  | cons i a ih =>
    change iter a (diff i (J.word μ k)) = 0
    cases k with
    | zero =>
      rw [J.word_zero, show diff i (fun _ => (1 : R)) = 0 from funext fun _ => sub_self _, iter_zero]
    | succ k =>
      rw [J.diff_word μ i k hk, iter_sum]
      apply Finset.sum_eq_zero
      intro j _
      simp only [List.length_cons] at ha
      rw [iter_map, ih _ (by omega) (by omega)]
      exact funext fun _ => map_zero _

/-- Top differences of holonomy are exactly products of degree-one
coefficients. In particular, all higher transport terms disappear. -/
theorem iter_top (a : List I) (ha : a.length ≤ n) (g : FreeGroup I) :
    iter a (J.word μ a.length) g = (a.map (fun i => J.c (μ i) 1)).prod := by
  induction a with
  | nil => exact J.zero _
  | cons i a ih =>
    change iter a (diff i (J.word μ (a.length+1))) g = _
    rw [J.diff_word μ i a.length ha, iter_sum, Finset.sum_eq_single 0]
    · rw [iter_map, Function.comp_apply, Nat.sub_zero, ih (by simp at ha; omega)]
      rfl
    · intro j hj₀ hj
      have hl : 0 < a.length := by
        by_contra! he
        have := Finset.mem_range.mp hj₀
        omega
      rw [iter_map, J.iter_high μ a _ (by simp at ha; omega) (by omega)]
      exact funext fun _ => map_zero _
    · simp

end Jet
end TwoLink.Ambient
