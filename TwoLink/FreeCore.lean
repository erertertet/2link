module

public import TwoLink.SeparatePieces
public import TwoLink.CyclicSplit

/-!
# Freeness of the finite part of a cyclic kernel

Instead of a general Grushko decomposition, use minimal intersections
and periodicity up to conjugacy. A repeated piece produces a nontrivial
finitely generated group normalized at nonzero height, contradicting
the character obstruction.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {W F : Type} [Group W] [Group F] {p : ℕ}

theorem finite_basis (F : Type) [Group F] [Group.FG F] [IsFreeGroup F] :
    Finite (IsFreeGroup.Generators F) := by
  classical
  let I := IsFreeGroup.Generators F
  obtain ⟨k,hk⟩ := exists_ne (1 : ModChar 2)
  have : Finite (F →* ModChar 2) := finite_hom_of_fg
  let m (i : I) : F →* ModChar 2 := IsFreeGroup.lift (fun j => if j = i then k else 1)
  apply Finite.of_injective m
  intro i j h
  by_contra hn
  have e := DFunLike.congr_fun h (IsFreeGroup.of i)
  simp only [m, IsFreeGroup.lift_of, ite_eq_right hn] at e
  exact hk e

theorem finite_free_core [Fact p.Prime] [IsFreeGroup F] {j : F →* W}
    (cmp : PComparison p j) (sep : ResiduallyP p W)
    {χ : W →* Multiplicative ℤ} {t : W} (ht : χ t = Multiplicative.ofAdd 1)
    {B : Subgroup χ.ker} (hb : Core B) : IsFreeGroup B := by
  by_contra hn
  obtain ⟨C,hc⟩ := minimal_exists p hb hn
  let ρ : W →* MulAut χ.ker := MulAut.conjNormal
  obtain ⟨i,k,hik,g,hg⟩ := repeated_piece (sep.subgroup χ.ker) hb
    (fun i => move (ρ (t^i)) C) (fun i => hc.moveBy _)
  let w := (t^k)⁻¹ * (g : W) * t^i
  have hw : χ w ≠ 1 := by
    intro he
    dsimp only [w] at he
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp g.property, mul_one, inv_mul_eq_one,
      map_pow, map_pow, ht] at he
    have h := congrArg Multiplicative.toAdd he
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Int.natCast_inj] at h
    exact hik h.symm
  have hs : move (ρ w) C = C := by
    have hconj : ρ (g : W) = MulAut.conj g := by ext; rfl
    dsimp only [w]
    rw [map_mul, map_mul, map_inv, hconj, move_mul, move_mul,
      show move (MulAut.conj g) (move (ρ (t^i)) C) = move (ρ (t^k)) C from hg,
      ← move_mul, inv_mul_cancel, move_one]
  have := hc.piece.fg
  let l := χ.ker.subtype.comp C.subtype
  let α : MulAut C := (moveEquiv (ρ w) C).trans (MulEquiv.subgroupCongr hs)
  have hz := no_normalized_image cmp sep l α w (fun _ => rfl) χ hw (fun x => x.val.property)
  apply hc.nonfree
  refine free_of_injection (1 : C →* FreeGroup Unit) (fun x y _ => ?_)
  exact Subtype.ext (Subtype.ext ((hz x).trans (hz y).symm))

end TwoLink.Algebra
