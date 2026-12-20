module

public import TwoLink.External.HigherHurTetra

/-!
# Alternating sums of realizable boundaries

Slide the initial triangular operation along the list of faces. One
symmetric table replaces the first two entries by their difference.
The five-row identities keep the same group law throughout this process.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur.Table

variable {S : Type} [Zero S] {n : ℕ}

def corner : {n : ℕ} → Table S (n+3) → Table S 3
  | 0,T => T
  | _+1,T => corner T.init

def square : {n : ℕ} → Table S (n+4) → Table S 4
  | 0,T => T
  | _+1,T => square T.init

local infixr:67 " ▹ " => pre

theorem corner_iff (T : Table S (n+3)) (a b c : S) :
    T.corner.tri.R a b c ↔ T.rel (a ▹ b ▹ c ▹ 0) := by
  induction n with
  | zero =>
    change T.rel ![a,b,c] ↔ _
    rw [show ![a,b,c] = (a ▹ b ▹ c ▹ (0 : Fin 0 → S)) by funext i; fin_cases i <;> rfl]
  | succ n ih =>
    rw [corner,ih]
    change T.rel (post (a ▹ b ▹ c ▹ 0) 0) ↔ _
    simp only [post_pre,post_flat]

theorem square_iff (T : Table S (n+4)) (a b c d : S) :
    T.square.rel ![a,b,c,d] ↔ T.rel (a ▹ b ▹ c ▹ d ▹ 0) := by
  induction n with
  | zero =>
    change T.rel ![a,b,c,d] ↔ _
    rw [show ![a,b,c,d] = (a ▹ b ▹ c ▹ d ▹ (0 : Fin 0 → S)) by funext i; fin_cases i <;> rfl]
  | succ n ih =>
    rw [square,ih]
    change T.rel (post (a ▹ b ▹ c ▹ d ▹ 0) 0) ↔ _
    simp only [post_pre,post_flat]

theorem initial (T : Table S (n+4)) (a b c : S) :
    T.corner.tri.R a b c ↔ T.square.init.tri.R a b c := by
  rw [corner_iff,first_iff,square_iff,pre_flat]

theorem shifted (T : Table S (n+4)) (a b c : S) :
    T.tail.corner.tri.R a b c ↔ T.corner.tri.R a b c := by
  rw [corner_iff,T.initial,← T.square.shift,last_iff,square_iff]
  rfl

theorem symmetry (T : Table S (n+4)) : T.corner.tri.Symmetric :=
  fun a b c h => (T.initial c b a).mpr (T.square.symmetric ((T.initial a b c).mp h))

private theorem casesFour {P : Fin (n+4) → Prop} (i : Fin (n+4))
    (a : P 0) (b : P (Fin.succ 0)) (c : P (Fin.succ (Fin.succ 0)))
    (d : P (Fin.succ (Fin.succ (Fin.succ 0))))
    (e : ∀ j : Fin n, P j.succ.succ.succ.succ) : P i :=
  Fin.cases a (fun j => Fin.cases b (fun k => Fin.cases c (fun l => Fin.cases d e l) k) j) i

private def reduction (a b c y : S) (v : Fin (n+1) → S) :
    Fin (n+5) → Fin (n+5) → S :=
  (0 ▹ a ▹ a ▹ 0) ▹
  (a ▹ 0 ▹ b ▹ y ▹ 0) ▹
  (a ▹ b ▹ 0 ▹ c ▹ v) ▹
  (0 ▹ y ▹ c ▹ 0 ▹ v) ▹
  (fun i => 0 ▹ 0 ▹ v i ▹ v i ▹ 0)

private def reducedRows (a b c y : S) (v : Fin (n+1) → S) :
    Fin (n+5) → Fin (n+4) → S :=
  (a ▹ a ▹ 0) ▹
  (a ▹ b ▹ y ▹ 0) ▹
  (a ▹ b ▹ c ▹ v) ▹
  (0 ▹ y ▹ c ▹ v) ▹
  (fun i => 0 ▹ 0 ▹ v i ▹ v i ▹ 0)

private theorem reduction_symmetric (a b c y : S) (v : Fin (n+1) → S)
    (i j : Fin (n+5)) :
    reduction a b c y v i j = reduction a b c y v j i := by
  induction i using casesFour <;> induction j using casesFour <;>
    simp only [reduction,pre_zero,pre_succ,Pi.zero_apply]

private theorem reduction_rows (a b c y : S) (v : Fin (n+1) → S) (i : Fin (n+5)) :
    row (reduction a b c y v) i = reducedRows a b c y v i := by
  funext j
  induction i using casesFour <;> induction j using casesFour <;>
    simp only [row,reduction,reducedRows,pre_zero,pre_succ,Pi.zero_apply,
      Fin.succ_succAbove_zero,Fin.zero_succAbove,Fin.succ_succAbove_succ]

theorem reduce (T : Table S (n+4)) {a b c y : S} {v : Fin (n+1) → S}
    (hr : T.corner.tri.R a b y) (hv : T.rel (a ▹ b ▹ c ▹ v)) :
    T.tail.rel (y ▹ c ▹ v) := by
  let k : Fin (n+5) := Fin.succ (Fin.succ (Fin.succ 0))
  have he : row (reduction a b c y v) k = 0 ▹ y ▹ c ▹ v := by
    rw [reduction_rows]
    simp only [k,reducedRows,pre_zero,pre_succ]
  change T.rel (0 ▹ y ▹ c ▹ v)
  rw [← he]
  apply T.horn _ (reduction_symmetric a b c y v)
  intro i hi
  rw [reduction_rows]
  induction i using casesFour with
  | a =>
    simp only [reducedRows,pre_zero]
    simpa only [pre_flat] using (T.corner_iff ..).mp (T.corner.tri.right a)
  | b =>
    simp only [reducedRows,pre_succ,pre_zero]
    exact (T.corner_iff ..).mp hr
  | c =>
    simp only [reducedRows,pre_succ,pre_zero]
    exact hv
  | d => exact (hi rfl).elim
  | e j =>
    simp only [reducedRows,pre_succ]
    exact (T.square_iff ..).mp (T.square.last_iff.mp (T.square.tail.tri.left (v j)))


variable {G : Type} [AddCommGroup G] (f : S → G)

def alt (v : Fin n → S) := ∑ i, (-1 : ℤ)^i.val • f (v i)

omit [Zero S] in
theorem alt_pre (a : S) (v : Fin n → S) : alt f (a ▹ v) = f a - alt f v := by
  simp [alt,Fin.sum_univ_succ,pow_succ,sub_eq_add_neg,Finset.sum_neg_distrib]

theorem alternating (T : Table S (n+3))
    (hf : ∀ a b c, T.corner.tri.R a b c → f a + f c = f b)
    {v : Fin (n+3) → S} (hv : T.rel v) : alt f v = 0 := by
  induction n with
  | zero =>
    have he : v = v 0 ▹ v 1 ▹ v 2 ▹ (0 : Fin 0 → S) := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hv ⊢
    have h := hf _ _ _ ((T.corner_iff ..).mpr hv)
    rw [alt_pre,alt_pre,alt_pre,← h]
    simp only [alt,Finset.univ_eq_empty,Finset.sum_empty]
    abel
  | succ n ih =>
    obtain ⟨a,v,rfl⟩ : ∃ a w, v = a ▹ w := ⟨_,_,(Fin.cons_self_tail v).symm⟩
    obtain ⟨b,v,rfl⟩ : ∃ b w, v = b ▹ w := ⟨_,_,(Fin.cons_self_tail v).symm⟩
    obtain ⟨c,v,rfl⟩ : ∃ c w, v = c ▹ w := ⟨_,_,(Fin.cons_self_tail v).symm⟩
    have ha : ∃ z, T.corner.tri.R a b z := by
      obtain ⟨w,hw⟩ := T.corner.tri.diff b a
      exact ⟨w,T.symmetry hw⟩
    obtain ⟨z,hz⟩ := ha
    have h := ih T.tail (fun i j k hj => hf i j k ((T.shifted ..).mp hj)) (T.reduce hz hv)
    rw [alt_pre] at h
    rw [alt_pre,alt_pre,← hf _ _ _ hz,← sub_eq_zero.mp h]
    abel

end TwoLink.External.HigherHur.Table
