module

public import TwoLink.CharacterRank

/-!
# Minimal nonfree intersections

A group with a finite core can admit many different such decompositions.
Consider nonempty finite intersections of all possible cores. If some
intersection is nonfree, minimize its number of mod-p characters. Such
a minimal intersection lies in a conjugate of every core.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {N : Type} [Group N] {B C D E : Subgroup N} {p : ℕ}

structure Core (B : Subgroup N) : Prop where
  fg : Group.FG B
  splitting : ∃ (Y : Type) (z : Y → N), FreeOver B z

theorem Core.moveBy (h : Core B) (α : MulAut N) : Core (move α B) := by
  obtain ⟨Y,z,hz⟩ := h.splitting
  have := h.fg
  exact ⟨Group.fg_of_surjective (f := (moveEquiv α B).toMonoidHom)
    (moveEquiv α B).surjective, Y, _, hz.moveBy α⟩

theorem Core.inf_fg (h : Core B) [Group.FG C] : Group.FG ↥(C ⊓ B) := by
  obtain ⟨_,_,hz⟩ := h.splitting
  obtain ⟨r,hr,_⟩ := hz.retract C
  exact Group.fg_of_surjective (f := r) (fun x => ⟨_,hr x⟩)

inductive Piece : Subgroup N → Prop
  | single {B : Subgroup N} (h : Core B) : Piece B
  | inter {C B : Subgroup N} (c : Piece C) (h : Core B) : Piece (C ⊓ B)

theorem Piece.fg (h : Piece C) : Group.FG C := by
  induction h with
  | single h => exact h.fg
  | inter _ h ih => exact h.inf_fg

theorem Piece.moveBy (h : Piece C) (α : MulAut N) : Piece (move α C) := by
  induction h with
  | single h => exact .single (h.moveBy α)
  | inter _ h ih => exact .inter ih (h.moveBy α)

structure MinimalPiece (p : ℕ) (C : Subgroup N) : Prop where
  piece : Piece C
  nonfree : ¬ IsFreeGroup C
  min : ∀ D : Subgroup N, Piece D → ¬ IsFreeGroup D → charCount p C ≤ charCount p D

theorem minimal_exists (p : ℕ) (h : Core B) (hn : ¬ IsFreeGroup B) :
    ∃ C : Subgroup N, MinimalPiece p C := by
  classical
  let P (n : ℕ) := ∃ D : Subgroup N, Piece D ∧ ¬ IsFreeGroup D ∧ charCount p D = n
  have hex : ∃ n, P n := ⟨_,B,.single h,hn,rfl⟩
  obtain ⟨C,hc,hne,he⟩ := Nat.find_spec hex
  exact ⟨C,hc,hne,fun D hd hd' => he ▸ Nat.find_min' hex ⟨D,hd,hd',rfl⟩⟩

namespace MinimalPiece

theorem moveBy (h : MinimalPiece p C) (α : MulAut N) : MinimalPiece p (move α C) := by
  refine ⟨h.piece.moveBy α,fun hf => h.nonfree (free_of_equiv (moveEquiv α C).symm),?_⟩
  rw [← charCount_congr p (moveEquiv α C)]
  exact h.min

variable [Fact p.Prime]

theorem le_core (h : MinimalPiece p C) (sep : ResiduallyP p N) (hb : Core B)
    (hn : ¬ IsFreeGroup ↥(C ⊓ B)) : C ≤ B := by
  have := h.piece.fg
  obtain ⟨_,_,hz⟩ := hb.splitting
  obtain ⟨r,hr,_⟩ := hz.retract C
  have sur := (sep.subgroup C).retract_onto
    (Subgroup.inclusion (inf_le_left : C ⊓ B ≤ C)) r hr (h.min _ (.inter h.piece hb) hn)
  intro c hc
  obtain ⟨x,hx⟩ := sur ⟨c,hc⟩
  exact (show (x : N) = c from congrArg Subtype.val hx) ▸ x.property.2

theorem le_piece (h : MinimalPiece p C) (sep : ResiduallyP p N) (hd : Piece D)
    (hn : ¬ IsFreeGroup ↥(C ⊓ D)) : C ≤ D := by
  induction hd with
  | single hb => exact h.le_core sep hb hn
  | @inter D B _ hb ih =>
    rw [← inf_assoc] at hn
    have le : C ≤ D := ih (by
      intro hf
      apply hn
      exact free_of_injection (Subgroup.inclusion (inf_le_left : C ⊓ D ⊓ B ≤ C ⊓ D))
        (fun _ _ he => Subtype.ext (congrArg (fun x : ↥(C ⊓ D) => (x : N)) he)))
    rw [inf_eq_left.mpr le] at hn
    exact le_inf le (h.le_core sep hb hn)

theorem eq_of_le (h : MinimalPiece p C) (sep : ResiduallyP p N) (hd : MinimalPiece p D)
    (le : D ≤ C) : D = C := by
  exact le_antisymm le (h.le_piece sep hd.piece (by rw [inf_eq_right.mpr le]; exact hd.nonfree))

theorem in_conjugate (h : MinimalPiece p C) (sep : ResiduallyP p N) (hb : Core B) :
    ∃ g, C ≤ conjSub g B := by
  by_contra! ht
  obtain ⟨_,_,hz⟩ := hb.splitting
  apply h.nonfree
  apply hz.subgroup_free
  intro g
  by_contra hn
  exact ht g (h.le_core sep (hb.moveBy (MulAut.conj g)) hn)

end MinimalPiece
end TwoLink.Algebra
