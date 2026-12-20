module

public import TwoLink.ParafreeProof.Rational
public import TwoLink.External.UniversalMatrix
public import TwoLink.External.UniversalOrder
public import TwoLink.External.UniversalSeries

/-!
# A normal p-power shift cover

Assemble the arguments of §§3–4. The input is a marked abelian basis
with the comparison and separation properties. With separation at all
primes, the ordered series construction supplies the division ring.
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

/-- A Linnell realization and the expansion theorem suffice because
all levels of the Frattini tower have p-power index. -/
theorem normal_shift_cover_of_linnell [Finite X] [Nontrivial X]
    (ds : RFRS G → ∃ (D : Type) (_ : DivisionRing D)
      (r : Published.Realization p G D), r.Linnell) (os : Published.OkunSchreve)
    (hab : AbelianBasis x) (cmp : PComparison p (FreeGroup.lift x)) (sep : ResiduallyP p G) :
    HasNormalShiftCover G p := by
  obtain ⟨Y,_,y,sur⟩ := complete_generators x
  obtain ⟨A,hA,cyc⟩ := Fox.square_block x y hab sur p
  let C := Frattini.chain cmp sep
  have index : ∀ n, ∃ r, (C.H n).index = p ^ r := Frattini.index p G
  obtain ⟨D,_,ρ,hρ⟩ := ds C
  obtain ⟨n,ξ,hi⟩ := Published.restriction_of_linnell ρ hρ os C index hA
  obtain ⟨r,e⟩ := index n
  obtain ⟨s⟩ := Inside.exists_of_comparison cmp e
  obtain ⟨hi₁,hi₂⟩ := hi s.toSection
  have coord : TwoCoordinates ((FreeGroup.lift x).subgroupComap (C.H n)) :=
    Frattini.coordinates (p := p) hab n
  obtain ⟨χ,u,hl,hr⟩ := primitive coord (Inside.detect cyc s hi₁) (Inside.detect cyc s hi₂)
  obtain ⟨B,_,D,d,h⟩ := normalize_frame (cmp.cover_pow _ e) (sep.subgroup _)
    (Inside.generate sur s) u hl hr
  exact h.cover e

omit [Group.FG G] in
/-- Every group separated by finite q-groups for all primes q has a
Linnell realization over each prime field. No RFRS hypothesis is needed. -/
theorem Published.linnell_of_residual (sep : ∀ q : ℕ, q.Prime → ResiduallyP q G) :
    ∃ (D : Type) (_ : DivisionRing D) (r : Published.Realization p G D), r.Linnell := by
  obtain ⟨_,_,_⟩ := ResidualOrder.biorder sep
  exact Published.OrderedSeries.existence p

theorem shift_pair_of_expansion [Finite X] [Nontrivial X]
    (os : Published.OkunSchreve)
    (hab : AbelianBasis x)
    (cmp : ∀ p : ℕ, p.Prime → PComparison p (FreeGroup.lift x))
    (sep : ∀ p : ℕ, p.Prime → ResiduallyP p G) : CoverPair G :=
  ⟨(normal_shift_cover_of_linnell (fun _ => Published.linnell_of_residual sep)
      os hab (cmp 2 (by decide)) (sep 2 (by decide))).forget,
   (normal_shift_cover_of_linnell (fun _ => Published.linnell_of_residual sep)
      os hab (cmp 3 (by decide)) (sep 3 (by decide))).forget⟩

/-- The one-prime variant still permits the original existence theorem. -/
theorem normal_shift_cover [Finite X] [Nontrivial X]
    (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hab : AbelianBasis x) (cmp : PComparison p (FreeGroup.lift x)) (sep : ResiduallyP p G) :
    HasNormalShiftCover G p :=
  normal_shift_cover_of_linnell (fun C => by
    obtain ⟨D,d,r,hl,_⟩ := jz G C p
    exact ⟨D,d,r,hl⟩) os hab cmp sep

theorem shift_pair [Finite X] [Nontrivial X]
    (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hab : AbelianBasis x)
    (cmp : ∀ p : ℕ, p.Prime → PComparison p (FreeGroup.lift x))
    (sep : ∀ p : ℕ, p.Prime → ResiduallyP p G) : CoverPair G :=
  ⟨(normal_shift_cover jz os hab (cmp 2 (by decide)) (sep 2 (by decide))).forget,
   (normal_shift_cover jz os hab (cmp 3 (by decide)) (sep 3 (by decide))).forget⟩

end TwoLink.Algebra
