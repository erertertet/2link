module

public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# A contractible free space for a discrete group

A point is a nonzero array of real coordinates with at most one
group label in each row. Use the product topology. To contract the
space, shift each row to its successor and fade it out while adding a
new vertex at row zero. The changeover times decrease to zero, so each
occupied row is copied before it disappears. No infinite sum is used.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Function Set Filter Topology
open scoped unitInterval Classical

variable {P : Type}

def Sparse (f : P → ℝ) : Prop := ∀ g h, f g ≠ 0 → f h ≠ 0 → g = h

def Valid (u : ℕ → P → ℝ) : Prop :=
  (∀ n, Sparse (u n)) ∧ ∃ n g, u n g ≠ 0

abbrev Total (P : Type) := {u : ℕ → P → ℝ // Valid u}

lemma Sparse.scale {a : P → ℝ} (ha : Sparse a) (c : ℝ) :
    Sparse (fun g => c * a g) :=
  fun g h hg hh => ha g h (right_ne_zero_of_mul hg) (right_ne_zero_of_mul hh)

def swapRow (s : ℝ) (a b : P → ℝ) (g : P) :=
  max (1-s) 0 * a g + max (s-1) 0 * b g

lemma swapRow_left {s : ℝ} (hs : s ≤ 1) (a b : P → ℝ) (g : P) :
    swapRow s a b g = (1-s) * a g := by
  rw [swapRow,max_eq_left (sub_nonneg.mpr hs),max_eq_right (sub_nonpos.mpr hs),
    zero_mul,add_zero]

lemma swapRow_right {s : ℝ} (hs : 1 ≤ s) (a b : P → ℝ) (g : P) :
    swapRow s a b g = (s-1) * b g := by
  rw [swapRow,max_eq_right (sub_nonpos.mpr hs),max_eq_left (sub_nonneg.mpr hs),
    zero_mul,zero_add]

lemma sparse_swap (s : ℝ) {a b : P → ℝ} (ha : Sparse a) (hb : Sparse b) :
    Sparse (swapRow s a b) := by
  rcases le_total s 1 with h|h
  · rw [show swapRow s a b = _ from funext (swapRow_left h a b)]
    exact ha.scale _
  rw [show swapRow s a b = _ from funext (swapRow_right h a b)]
  exact hb.scale _

variable [Group P]

def seed (g : P) := if g = 1 then (1:ℝ) else 0

lemma seed_sparse : Sparse (seed (P := P)) := by
  intro g h hg hh
  simp [seed] at hg hh
  exact hg.trans hh.symm

def start (t : I) (x : Total P) : ℕ → P → ℝ
  | 0 => seed
  | n+1 => fun g => (1-t.val) * x.val n g

def clock (t : I) (n : ℕ) : ℝ := (n+2:ℝ) * t.val

def step (t : I) (x : Total P) (n : ℕ) :=
  swapRow (clock t n) (x.val n) (start t x n)

theorem step_valid (t : I) (x : Total P) : Valid (step t x) := by
  constructor
  · intro n
    apply sparse_swap _ (x.property.1 n)
    cases n with
    | zero => exact seed_sparse
    | succ n => exact (x.property.1 n).scale _
  by_cases ht : t.val = 1
  · refine ⟨0,1,?_⟩
    norm_num [step,swapRow,clock,start,seed,ht]
  obtain ⟨n,g,hg⟩ := x.property.2
  by_cases hs : clock t n < 1
  · refine ⟨n,g,?_⟩
    rw [step,swapRow_left hs.le]
    exact mul_ne_zero (sub_pos.mpr hs).ne' hg
  have h : 1 < clock t (n+1) := by
    simp only [clock,Nat.cast_add,Nat.cast_one] at hs ⊢
    have hp : 0 < t.val := t.property.1.lt_of_ne (by intro e; rw [← e] at hs; simp at hs)
    linarith
  refine ⟨n+1,g,?_⟩
  rw [step,swapRow_right h.le,start]
  exact mul_ne_zero (sub_pos.mpr h).ne' (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hg)

def vertex (P : Type) [Group P] : Total P :=
  ⟨fun n => if n = 0 then seed else fun _ => 0,by
    refine ⟨fun n => ?_,0,1,by simp [seed]⟩
    cases n
    · exact seed_sparse
    · simp [Sparse]⟩

omit [Group P] in
theorem coordinate (n : ℕ) (g : P) : Continuous (fun x : Total P => x.val n g) :=
  (continuous_apply g).comp ((continuous_apply n).comp continuous_subtypeVal)

theorem step_continuous : Continuous (fun z : I × Total P => step z.1 z.2) := by
  refine continuous_pi fun n => continuous_pi fun g => ?_
  have hs : Continuous (fun z : I × Total P => clock z.1 n) :=
    continuous_const.mul continuous_fst.subtypeVal
  have h : Continuous (fun z : I × Total P => start z.1 z.2 n g) := by
    cases n with
    | zero => exact continuous_const
    | succ n =>
      change Continuous (fun z : I × Total P => (1-z.1.val) * z.2.val n g)
      exact (continuous_const.sub continuous_fst.subtypeVal).mul
        ((coordinate n g).comp continuous_snd)
  exact (((continuous_const.sub hs).max continuous_const).mul
    ((coordinate n g).comp continuous_snd)).add
      (((hs.sub continuous_const).max continuous_const).mul h)

instance contractible : ContractibleSpace (Total P) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨vertex P,⟨{
    toFun := fun z => ⟨step z.1 z.2,step_valid _ _⟩
    continuous_toFun := step_continuous.subtype_mk _
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · apply Subtype.ext
    funext n g
    change step 0 x n g = x.val n g
    rw [step,swapRow_left (by simp [clock])]
    simp [clock]
  apply Subtype.ext
  funext n g
  change step 1 x n g = (vertex P).val n g
  have h : 1 ≤ clock 1 n := by simp [clock]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [step,swapRow_right h]
  cases n <;> norm_num [clock,vertex,start]

end TwoLink.External.Milnor
