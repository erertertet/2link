module

public import TwoLink.Ambient.Jets

/-!
# A real skew-matrix detector for each Magnus coefficient

For a word w of length d take the labelled path 0, ..., d. Give the
i-labelled edges weight +1 in the forward direction and -1 in reverse.
Among paths of length d from 0 to d only the all-forward path contributes.
This avoids complexification and any polynomial identity theorem.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra Magnus

abbrev Square (R : Type) (N : ℕ) := Matrix (Fin N) (Fin N) R

def Skew {R : Type} [Ring R] {N : ℕ} (M : Square R N) : Prop :=
  ∀ p q, M p q = -M q p

namespace PathMatrix

variable (R : Type) [Ring R] {I : Type} [DecidableEq I]

/-- The matrix of the arrows with label i. -/
def forward (w : List I) (i : I) (p q : Fin (w.length+1)) : R :=
  if p.val + 1 = q.val ∧ w[p.val]? = some i then 1 else 0

def edge (w : List I) (i : I) : Square R (w.length+1) :=
  Matrix.of fun p q => forward R w i p q - forward R w i q p

theorem skew (w : List I) (i : I) : Skew (edge R w i) := by
  intro p q
  simp only [edge, Matrix.of_apply, neg_sub]

theorem entry (w a : List I) (p : Fin (w.length+1)) (hp : p.val + a.length ≤ w.length) :
    (a.map (edge R w)).prod p (Fin.last w.length) =
      if w.drop p.val = a then 1 else 0 := by
  induction a generalizing p with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    have hh : p = Fin.last w.length ↔ w.drop p.val = [] := by
      rw [← List.length_eq_zero_iff, List.length_drop, Fin.ext_iff, Fin.val_last]
      omega
    simp only [hh]
  | cons i a ih =>
    simp only [List.length_cons] at hp
    have hl : p.val < w.length := by omega
    let r : Fin (w.length+1) := ⟨p.val+1, by omega⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [ih r (by dsimp [r]; omega), List.drop_eq_getElem_cons hl]
      have hv : r.val + 1 ≠ p.val := by dsimp [r]; omega
      simp only [edge, Matrix.of_apply, forward, List.getElem?_eq_getElem hl,
        Option.some.injEq, hv, false_and, ite_false, sub_zero, List.cons.injEq]
      change (if p.val+1 = p.val+1 ∧ w[p.val] = i then (1 : R) else 0) *
        (if w.drop (p.val+1) = a then 1 else 0) = _
      by_cases he : w[p.val] = i <;> simp [he]
    · intro q _ hq
      have hne : p.val + 1 ≠ q.val := fun e => hq (Fin.ext e.symm)
      by_cases hq' : q.val + 1 = p.val
      · have ha : w.drop q.val ≠ a := by
          intro e
          have := congrArg List.length e
          rw [List.length_drop] at this
          omega
        rw [ih q (by omega), ite_eq_right ha, mul_zero]
      · simp [edge,forward,hne,hq']
    · simp

theorem detect (w a : List I) (h : a.length = w.length) :
    (a.map (edge R w)).prod 0 (Fin.last w.length) =
      if a = w then 1 else 0 := by
  rw [entry R w a 0 (by simp [h])]
  simp [eq_comm]

end PathMatrix

/-- All first-order orthogonal holonomy prescribed on the tuple lifts
to order n. The representation lives on G itself. -/
def JetLifts (R : Type) [Ring R] {G : Type} [Group G] {m : ℕ} (μ : Fin m → G) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (N : ℕ) (B : Fin m → Square R N), (∀ i, Skew (B i)) →
    ∃ J : Jet G (Square R N) n, ∀ i, J.c (μ i) 1 = B i

variable {R G : Type} [Ring R] [Group G] {m : ℕ} {μ : Fin m → G}

/-- The (0,d) entry of degree d differs from the Magnus coefficient by
a function of degree at most d-1. -/
theorem detector_degree {n : ℕ} (w : List (Fin m)) (hw : w.length ≤ n)
    (J : Jet G (Square R (w.length+1)) n)
    (hJ : ∀ i, J.c (μ i) 1 = PathMatrix.edge R w i)
    (a : List (Fin m)) (ha : a.length = w.length) :
    iter a ((Matrix.entryAddMonoidHom R 0 (Fin.last w.length)) ∘ J.word μ w.length -
      (Int.castAddHom R) ∘ coeff w) = 0 := by
  rw [iter_sub, iter_map, iter_map, sub_eq_zero]
  funext g
  simp only [Function.comp_apply, iter_coeff a w ha]
  have he := J.iter_top μ a (ha ▸ hw) g
  rw [ha] at he
  rw [he, funext hJ]
  change (a.map (PathMatrix.edge R w)).prod 0 (Fin.last w.length) = _
  rw [PathMatrix.detect R w a ha]
  split <;> simp

/-- Every coefficient through degree n vanishes on a word sent into
γ_(n+1) by the marked homomorphism. -/
theorem JetLifts.coeff_eq [CharZero R] (lift : JetLifts R μ)
    {n : ℕ} {g : FreeGroup (Fin m)} (hg : FreeGroup.lift μ g ∈ series G n)
    (w : List (Fin m)) (hw : w.length ≤ n) : coeff w g = coeff w 1 := by
  suffices ∀ k ≤ n, ∀ a : List (Fin m), a.length ≤ k → coeff a g = coeff a 1 from
    this n le_rfl w hw
  intro k hk
  induction k with
  | zero =>
    intro a ha
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
    rfl
  | succ k ih =>
    intro a ha
    rcases ha.lt_or_eq with h | h
    · exact ih (by omega) a (by omega)
    obtain ⟨J,hJ⟩ := lift n (by omega) _ (PathMatrix.edge R a) (PathMatrix.skew R a)
    have eq := eval_eq (ih (by omega)) _ (fun b hb =>
      detector_degree a (h.le.trans hk) J hJ b (hb.trans h.symm))
    simp only [Pi.sub_apply, Function.comp_apply, Jet.word, map_one, J.kills hg (h.le.trans hk)] at eq
    exact Int.cast_injective (α := R) (sub_right_injective eq)

/-- Algebraic part of the definite-form theorem. -/
theorem JetLifts.test [CharZero R] (lift : JetLifts R μ)
    (dim : DimensionTheorem) (hμ : AbelianBasis μ) : NilTest μ := by
  apply test_of_separation hμ
  intro n g hg h
  exact hg (dim m n g (lift.coeff_eq h))

end TwoLink.Ambient
