module

public import TwoLink.ParafreeProof.Tails
public import TwoLink.Covers

/-!
# From a controlled generating frame to a shift cover

The nontrivial part is freeness of the finite core. The two tails then
give the presentation and homology argument in TwoLink.Covers.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

def HasNormalShiftCover (P : Type) [Group P] (p : ℕ) : Prop :=
  ∃ (W : Subgroup P) (_ : W.Normal) (r : ℕ), W.index = p ^ r ∧
    ∃ (C A : Type) (_ : Finite C) (_ : Finite A) (D : ShiftBasis W C A),
      D.Detects (ZMod p)

namespace HasNormalShiftCover

variable {P : Type} [Group P] {p : ℕ}

theorem forget (h : HasNormalShiftCover P p) : HasShiftCover P p := by
  obtain ⟨W,_,r,e,s⟩ := h
  exact ⟨W,r,e,s⟩

theorem fiber (h : HasNormalShiftCover P p) :
    ∃ W : Subgroup P, W.Normal ∧ (∃ r : ℕ, W.index = p ^ r) ∧ FreeByCyclic W := by
  obtain ⟨W,_,r,e,_,_,_,_,D,_⟩ := h
  exact ⟨W,inferInstance,⟨r,e⟩,D.freeByCyclic⟩

end HasNormalShiftCover

namespace Frame

variable {W X Y : Type} [Group W] [Finite X] [Finite Y]
  {p d : ℕ} [Fact p.Prime] {D : Frame W X Y}

theorem Controlled.shift (h : D.Controlled p d) :
    ∃ (C : Type) (_ : Finite C) (S : ShiftBasis W C X), S.Detects (ZMod p) := by
  have := D.middle_fg d
  have := h.middle_free
  let C := IsFreeGroup.Generators (D.middle d)
  let e : FreeGroup C ≃* D.middle d := IsFreeGroup.mulEquiv _
  let core (i : C) := (e (FreeGroup.of i) : D.χ.ker)
  let last (j : X) : D.middle d :=
    ⟨D.slide (-((d:ℤ)+d)) (D.x j),D.x_mid _ le_rfl (by omega) _⟩
  have eval : FreeGroup.lift core = (D.middle d).subtype.comp e.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  let S : ShiftBasis W C X := {
    χ := D.χ
    t := D.t
    ht := D.ht₁
    basis := Sum.elim core (D.tail d)
    free := h.split.basis e
    edge := fun j => e.symm (last j)
    up := by
      intro j n
      simp only [Sum.elim_inr,tail,label,place,D.slide_up,Nat.cast_add,Nat.cast_one,add_assoc]
    down := by
      intro j n
      simp only [Sum.elim_inr,tail,label,place,D.slide_up]
      congr 1
      omega
    enter := by
      intro j
      change MulAut.conjNormal D.t (D.slide (-((d:ℤ)+d+1+(0:ℕ))) (D.x j)) =
        FreeGroup.lift core (e.symm (last j))
      rw [D.slide_up,eval,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.apply_symm_apply]
      change _ = D.slide (-((d:ℤ)+d)) (D.x j)
      congr 1
      omega
  }
  refine ⟨C,finite_basis _,S,?_⟩
  intro f hf
  apply (h.comparison _ (pgroup_modChar p)).1
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,MonoidHom.one_apply]
  cases i with
  | none => exact hf none
  | some j =>
    have he : f (D.slide (place d (.inl (j,0))) (D.x j)) = 1 := hf (some j)
    rw [slide,MulAut.conjNormal_apply,map_mul,map_mul,map_inv,mul_comm (f (D.t ^ _)),
      mul_inv_cancel_right] at he
    exact he

theorem Controlled.cover {P : Type} [Group P] {U : Subgroup P} [U.Normal] {r : ℕ}
    {D : Frame U X Y} (h : D.Controlled p d) (e : U.index = p^r) :
    HasNormalShiftCover P p := by
  obtain ⟨C,_,S,hS⟩ := h.shift
  exact ⟨U,inferInstance,r,e,C,X,inferInstance,inferInstance,S,hS⟩

end Frame
end TwoLink.Algebra
