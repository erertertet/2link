module

public import TwoLink.ParafreeProof.Rational

/-!
# A normal p-power shift cover

Assemble the arguments of §§3–4. The input is a marked abelian basis
with the comparison and separation properties at just one prime.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

open Gradient

variable {G X : Type} [Group G] [Group.FG G] {p : ℕ} [Fact p.Prime]
  {x : X → G}

/-- Complete any prescribed tuple by a finite generating tuple. -/
theorem complete_generators (x : X → G) :
    ∃ (Y : Type) (_ : Finite Y) (y : Y → G), Function.Surjective (Fox.eval x y) := by
  obtain ⟨Y,_,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let y (i : Y) := f (FreeGroup.of i)
  have eq : (Fox.eval x y).comp (FreeGroup.map Sum.inr) = f := by
    apply FreeGroup.ext_hom
    intro i
    simp only [Fox.eval,MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.lift_apply_of,
      Sum.elim_inr,y]
  refine ⟨Y,inferInstance,y,fun g => ?_⟩
  obtain ⟨w,rfl⟩ := hf g
  exact ⟨_,DFunLike.congr_fun eq w⟩

/-- No preprint theorem is an input here. The two external statements
concern general matrices over group algebras of RFRS groups. -/
theorem normal_shift_cover [Finite X] [Nontrivial X]
    (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hab : AbelianBasis x) (cmp : PComparison p (FreeGroup.lift x)) (sep : ResiduallyP p G) :
    HasNormalShiftCover G p := by
  obtain ⟨Y,_,y,sur⟩ := complete_generators x
  obtain ⟨A,hA,cyc⟩ := Fox.square_block x y hab sur p
  let C := Frattini.chain cmp sep
  obtain ⟨n,ξ,hi⟩ := Published.restriction jz os C hA
  have index : ∃ r, (C.H n).index = p ^ r := Frattini.index p G n
  obtain ⟨r,e⟩ := index
  obtain ⟨s⟩ := Inside.exists_of_comparison cmp e
  obtain ⟨hi₁,hi₂⟩ := hi s.toSection
  have coord : TwoCoordinates ((FreeGroup.lift x).subgroupComap (C.H n)) :=
    Frattini.coordinates (p := p) hab n
  obtain ⟨χ,u,hl,hr⟩ := primitive coord (Inside.detect cyc s hi₁) (Inside.detect cyc s hi₂)
  obtain ⟨B,_,D,d,h⟩ := normalize_frame (cmp.cover_pow _ e) (sep.subgroup _)
    (Inside.generate sur s) u hl hr
  exact h.cover e

theorem shift_pair [Finite X] [Nontrivial X]
    (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hab : AbelianBasis x)
    (cmp : ∀ p : ℕ, p.Prime → PComparison p (FreeGroup.lift x))
    (sep : ∀ p : ℕ, p.Prime → ResiduallyP p G) : CoverPair G :=
  ⟨(normal_shift_cover jz os hab (cmp 2 (by decide)) (sep 2 (by decide))).forget,
   (normal_shift_cover jz os hab (cmp 3 (by decide)) (sep 3 (by decide))).forget⟩

end TwoLink.Algebra
