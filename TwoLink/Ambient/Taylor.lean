module

public import TwoLink.Ambient.Magnus

/-!
# A discrete Taylor formula on the free group

For an arbitrary abelian group of values, vanishing of all differences
of length n+1 gives an expansion in the integral Magnus coefficients
of length at most n. This handles all higher-order holonomy terms at once.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Magnus

variable {I A B : Type} [AddCommGroup A] [AddCommGroup B]

def iter : List I → (FreeGroup I → A) → (FreeGroup I → A)
  | [] => id
  | i::w => fun f => iter w (diff i f)

theorem iter_add (a : List I) (f g : FreeGroup I → A) :
    iter a (f+g) = iter a f + iter a g := by
  induction a generalizing f g with
  | nil => rfl
  | cons i w ih =>
    have h : diff i (f+g) = diff i f + diff i g := by
      funext x
      simp only [diff, Pi.add_apply]
      abel
    simp only [iter, h, ih]

@[simp] theorem iter_zero (a : List I) : iter a (0 : FreeGroup I → A) = 0 := by
  simpa using (iter_add a (0 : FreeGroup I → A) 0).symm

theorem iter_sub (a : List I) (f g : FreeGroup I → A) :
    iter a (f-g) = iter a f - iter a g := by
  rw [eq_sub_iff_add_eq, ← iter_add, sub_add_cancel]

theorem iter_map (a : List I) (L : A →+ B) (f : FreeGroup I → A) :
    iter a (L ∘ f) = L ∘ iter a f := by
  induction a generalizing f with
  | nil => rfl
  | cons i w ih =>
    have he : diff i (L ∘ f) = L ∘ diff i f :=
      funext fun x => (map_sub L _ _).symm
    simp only [iter, he, ih]

theorem iter_sum {α : Type} (a : List I) (s : Finset α) (f : α → FreeGroup I → A) :
    iter a (∑ i ∈ s, f i) = ∑ i ∈ s, iter a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iter_add, ih]

/-- The degree-d coefficient has Kronecker delta as its d-th difference. -/
theorem iter_coeff [DecidableEq I] (a w : List I) (h : a.length = w.length)
    (g : FreeGroup I) : iter a (coeff w) g = if a = w then 1 else 0 := by
  induction a generalizing w with
  | nil =>
    obtain rfl : w = [] := List.length_eq_zero_iff.mp h.symm
    simp [iter]
  | cons i a ih =>
    cases w with
    | nil => simp at h
    | cons j w =>
      simp only [iter, diff_coeff]
      by_cases hi : j = i
      · subst j
        simp only [ite_true, ih w (by simpa using h), List.cons.injEq, true_and]
      · simp [hi,Ne.symm hi]

variable [Fintype I]

/-- Sum over all words of length at most n. -/
def words : ℕ → (List I → A) → A
  | 0 => fun f => f []
  | n+1 => fun f => f [] + ∑ i : I, words n (fun a => f (i::a))

theorem words_congr {n : ℕ} {f g : List I → A}
    (h : ∀ a, a.length ≤ n → f a = g a) : words n f = words n g := by
  induction n generalizing f g with
  | zero => exact h [] le_rfl
  | succ n ih =>
    simp only [words, h [] (Nat.zero_le _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih fun a ha => h (i::a) (Nat.succ_le_succ ha)

@[simp] theorem words_zero (n : ℕ) : words n (fun _ : List I => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih]

theorem words_sub (n : ℕ) (f g : List I → A) :
    words n f - words n g = words n (fun a => f a - g a) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [words, ← ih, Finset.sum_sub_distrib]
    abel

variable [DecidableEq I]

def expansion (n : ℕ) (f : FreeGroup I → A) (g : FreeGroup I) : A :=
  words n fun w => coeff w g • iter w f 1

theorem expansion_one (n : ℕ) (f : FreeGroup I → A) : expansion n f 1 = f 1 := by
  cases n <;> simp [expansion, words, iter]

theorem diff_expansion (n : ℕ) (f : FreeGroup I → A) (j : I) :
    diff j (expansion (n+1) f) = expansion n (diff j f) := by
  funext x
  simp only [diff, expansion, words, coeff_nil, one_smul, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [words_sub]
    apply words_congr
    intro a _
    simp only [coeff_of_mul, ite_true, add_smul, add_sub_cancel_left, iter]
  · intro i _ hi
    simp only [coeff_of_mul, ite_eq_right hi, add_zero, sub_self]
  · simp

/-- Taylor's formula, with a finite sum and no convergence hypotheses. -/
theorem taylor (n : ℕ) (f : FreeGroup I → A)
    (h : ∀ a : List I, a.length = n+1 → iter a f = 0) : f = expansion n f := by
  induction n generalizing f with
  | zero =>
    refine diff_ext (expansion_one _ _).symm fun i => ?_
    have hi : diff i f = 0 := h [i] rfl
    rw [hi]
    funext x
    simp [diff, expansion, words]
  | succ n ih =>
    refine diff_ext (expansion_one _ _).symm fun i => ?_
    rw [diff_expansion]
    exact ih _ (fun a ha => h (i::a) (by simp [ha]))

/-- Equality of lower coefficients suffices for functions of lower degree. -/
theorem eval_eq {n : ℕ} {g : FreeGroup I}
    (h : ∀ w : List I, w.length ≤ n → coeff w g = coeff w 1)
    (f : FreeGroup I → A) (hf : ∀ a : List I, a.length = n+1 → iter a f = 0) :
    f g = f 1 := by
  rw [taylor n f hf]
  exact words_congr fun a ha => congrArg (fun z : ℤ => z • iter a f 1) (h a ha)

end TwoLink.Ambient.Magnus
