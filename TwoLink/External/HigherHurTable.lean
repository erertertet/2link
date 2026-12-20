module

public import TwoLink.External.HigherHurGroup

/-!
# Symmetric face tables

The n-faces shared by the facets of an (n+2)-simplex form a symmetric
table, with the diagonal omitted. A row is realizable if it is the
boundary of a single (n+1)-simplex. The horn property recovers the one
missing row when every other row is realizable. Deleting an initial or
terminal constant face preserves all four properties of these tables.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

variable {S : Type} [Zero S] {m : ℕ}

def row (M : Fin (m+1) → Fin (m+1) → S) (i : Fin (m+1)) : Fin m → S :=
  fun j => M i (i.succAbove j)

structure Table (S : Type) [Zero S] (m : ℕ) where
  rel : (Fin m → S) → Prop
  flat : rel 0
  dup (k : ℕ) (hk : k+1 < m) (a : S) :
    rel fun i => if i.val = k ∨ i.val = k+1 then a else 0
  fill (l : Fin m) (v : Fin m → S) : ∃ a, rel (Function.update v l a)
  horn (M : Fin (m+1) → Fin (m+1) → S) (hs : ∀ i j, M i j = M j i)
    (l : Fin (m+1)) : (∀ i, i ≠ l → rel (row M i)) → rel (row M l)

namespace Table

def pre (a : S) (v : Fin m → S) : Fin (m+1) → S := Fin.cons a v

def post (v : Fin m → S) (a : S) : Fin (m+1) → S := Fin.snoc v a

omit [Zero S] in section

@[simp] theorem pre_zero (a : S) (v : Fin m → S) : pre a v 0 = a := rfl

@[simp] theorem pre_succ (a : S) (v : Fin m → S) (i : Fin m) : pre a v i.succ = v i :=
  Fin.cons_succ ..

@[simp] theorem post_last (a : S) (v : Fin m → S) : post v a (Fin.last m) = a :=
  Fin.snoc_last ..

@[simp] theorem post_cast (a : S) (v : Fin m → S) (i : Fin m) : post v a i.castSucc = v i :=
  Fin.snoc_castSucc ..

end

@[simp] theorem pre_flat : pre (0:S) (0 : Fin m → S) = 0 := by
  funext i
  cases i using Fin.cases <;> simp

@[simp] theorem post_flat : post (0 : Fin m → S) 0 = 0 := by
  funext i
  cases i using Fin.lastCases <;> simp

omit [Zero S] in
theorem post_pre (a : S) (v : Fin m → S) (b : S) :
    post (pre a v) b = pre a (post v b) := (Fin.cons_snoc_eq_snoc_cons ..).symm

private def before (M : Fin (m+1) → Fin (m+1) → S) : Fin (m+2) → Fin (m+2) → S :=
  pre 0 (fun i => pre 0 (M i))

private def after (M : Fin (m+1) → Fin (m+1) → S) : Fin (m+2) → Fin (m+2) → S :=
  post (fun i => post (M i) 0) 0

private theorem row_before (M : Fin (m+1) → Fin (m+1) → S) (i : Fin (m+1)) :
    row (before M) i.succ = pre 0 (row M i) := by
  funext j
  cases j using Fin.cases <;> simp [row,before]

private theorem row_after (M : Fin (m+1) → Fin (m+1) → S) (i : Fin (m+1)) :
    row (after M) i.castSucc = post (row M i) 0 := by
  funext j
  cases j using Fin.lastCases with
  | cast j => simp [row,after,Fin.castSucc_succAbove_castSucc]
  | last =>
    have h : i.castSucc ≤ (Fin.last m).castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)
    rw [row,Fin.succAbove_of_le_castSucc _ _ h]
    simp [after,Fin.succ_last]

variable (T : Table S (m+1))

def tail : Table S m where
  rel v := T.rel (pre 0 v)
  flat := by rw [pre_flat]; exact T.flat
  dup k hk a := by
    convert T.dup (k+1) (by omega) a using 1
    funext i
    cases i using Fin.cases <;> simp
  fill l v := by
    obtain ⟨a,h⟩ := T.fill l.succ (pre 0 v)
    refine ⟨a,?_⟩
    convert h using 1
    funext i
    cases i using Fin.cases <;> simp [Function.update_apply,Ne.symm (Fin.succ_ne_zero l)]
  horn M hs l h := by
    rw [← row_before]
    apply T.horn _ _ l.succ
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        have hr : row (before M) 0 = 0 := by ext; simp [row,before]
        rw [hr]
        exact T.flat
      | succ i => rw [row_before]; exact h i (fun e => hi (congrArg Fin.succ e))
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [before,hs]

def init : Table S m where
  rel v := T.rel (post v 0)
  flat := by rw [post_flat]; exact T.flat
  dup k hk a := by
    convert T.dup k (by omega) a using 1
    funext i
    cases i using Fin.lastCases with
    | last => simp [show m ≠ k from by omega,show m ≠ k+1 from by omega]
    | cast i => simp
  fill l v := by
    obtain ⟨a,h⟩ := T.fill l.castSucc (post v 0)
    refine ⟨a,?_⟩
    convert h using 1
    funext i
    cases i using Fin.lastCases <;> simp [Function.update_apply,Ne.symm (Fin.castSucc_ne_last l)]
  horn M hs l h := by
    rw [← row_after]
    apply T.horn _ _ l.castSucc
    · intro i hi
      cases i using Fin.lastCases with
      | last =>
        have hr : row (after M) (Fin.last _) = 0 := by ext; simp [row,after]
        rw [hr]
        exact T.flat
      | cast i => rw [row_after]; exact h i (fun e => hi (congrArg Fin.castSucc e))
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [after,hs]

end Table
end TwoLink.External.HigherHur
