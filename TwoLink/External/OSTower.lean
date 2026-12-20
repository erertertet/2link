module

public import TwoLink.External.OSPolynomial

/-!
# Exhaustion by the invariant rings

Any filtration by normal subgroups with abelian successive quotients
that refines the given RFRS chain gives a concrete tower. The
diagonal is the ordinary group ring. The other levels use the
simultaneous expansion test for all orders on the next quotient.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function Filter

variable {p : ℕ} {G D : Type} [Group G] [DivisionRing D]
  {r : Realization p G D} {A : RFRS G}

/-- The algebraic part of a refinement. Order choices are postponed to
the restriction step. -/
structure Filtration (A : RFRS G) where
  K : ℕ → Subgroup G
  start : K 0 = ⊤
  sub : ∀ i, K i ≤ A.H i
  normal : ∀ i, (K i).Normal
  P : ℕ → Type
  comm : ∀ i, CommGroup (P i)
  σ : ∀ i, letI := comm i; K i →* P i
  onto : ∀ i, Surjective (σ i)
  ker : ∀ i, letI := comm i; kernel (σ i) = K (i+1)

namespace Filtration

attribute [local instance] normal comm

variable (F : Filtration A) (hl : r.Linnell)

def level (hl : r.Linnell) (F : Filtration A) (i : ℕ) : ℕ → Invariant r (F.K i)
  | 0 => ordinary r (F.K i)
  | n+1 => Invariant.step hl (F.K i) (level hl F (i+1) n)

include hl in
lemma monotone_level (i m : ℕ) :
    (F.level hl i m).ring ≤ (F.level hl i (m+1)).ring := by
  induction m generalizing i with
  | zero =>
    let R := F.level hl i 1
    exact finite_le R.scalars R.atoms
  | succ m ih =>
    simp only [level]
    exact Invariant.step_mono hl _ (ih _)

def tower (hl : r.Linnell) (F : Filtration A) : Ordered.Tower A r where
  K := F.K
  start := F.start
  sub := F.sub
  R n i := (F.level hl i (n-i)).ring
  next n i h := by
    rw [show n+1-i = n-i+1 by omega]
    exact F.monotone_level hl i _
  scalars n c := (F.level hl n _).scalars c
  atoms n g h := (F.level hl n _).atoms g h
  diagonal n d h := by
    rw [Nat.sub_self, level] at h
    exact diagonal h
  lead i d := leading r (F.σ i) (F.onto i) d
  fraction n i h d hd _ := by
    rw [show n-i = n-(i+1)+1 by omega,level] at hd
    have good : (F.level hl (i+1) (n-(i+1))).Good (F.K i) d := hd
    exact common hl (F.onto i) good.1
  lower n i h d hd _ _ ha := by
    rw [show n-i = n-(i+1)+1 by omega,level] at hd
    have good : (F.level hl (i+1) (n-(i+1))).Good (F.K i) d := hd
    exact good.lower (F.onto i) (F.ker i) ha
  invert n i h d hd _ hi := by
    rw [show n-i = n-(i+1)+1 by omega,level] at hd ⊢
    have good : (F.level hl (i+1) (n-(i+1))).Good (F.K i) d := hd
    exact good.inverse hl (F.onto i) (F.ker i) hi
  piece i S c u hu _ _ hd _ ha := by
    have e := Invariant.lead_piece hl (F.onto i) S c u hu hd ha
    rwa [F.ker i] at e

include hl in
theorem exhaustion [Fact p.Prime] (d : D) : ∀ᶠ n in atTop, d ∈ (F.level hl 0 n).ring :=
  (F.tower hl).exhausted hl d

end Filtration
end TwoLink.Algebra.Published.OS
