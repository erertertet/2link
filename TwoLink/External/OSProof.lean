module

public import TwoLink.External.OSChart

/-!
# The ordered restriction theorem

This proves the Okun–Schreve input used by the matrix argument. For
a finitely generated group, any Linnell realization over the prime
field and any RFRS chain admit the following construction. For every
finite family in the division ring, two ordered expansions along a
single finite flag suffice. The final integral character works for
every section of the same finite quotient.

## Proof guide

1. `OSGrading`, `OSOre` and `OSFraction` realize each division subring
   by right fractions of a crossed product. Its coefficients incorporate
   their section monomials, so every ordered expansion takes values in
   a series ring over the original division ring.
2. `OSLeading`, `OSChange` and `OSCommon` control the homogeneous
   coefficients under inversion, conjugation and changes of order. A
   common denominator bounds the possibilities for the first term.
3. `OSInvariant`, `OSPolynomial` and `OSTower` build the invariant
   rings. The exhaustion argument in `Novikov` places each element in
   all sufficiently deep rings. `OSProjection` proves that cutting an
   element into coset components preserves membership.
4. `OSCharacters` and `OSFlag` use the torsion-free parts of successive
   abelianizations to define finite lexicographic flags on the chosen
   subgroups. `OSProduct` and `OSIterated` calculate the expansions in
   both orders. At the stopping depth their coefficients are finite
   group-ring elements over the common kernel.
5. `OSRead` and `OSChart` extract individual coefficients and prove
   the support and fraction identities. Below, `OS.invariantRings`
   combines the charts with the tower. `Novikov` then chooses one
   integral character satisfying finitely many sign tests and transports
   the expansions to every section.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published

namespace OS

open Function Ordered

variable {p : ℕ} [Fact p.Prime] {G D : Type} [Group G] [Group.FG G]
  [DivisionRing D] {r : Realization p G D} {A : RFRS G}

def stage (hl : r.Linnell) {n : ℕ} (δ : Direction (A.H n)) (h : Complete hl A n 0 δ) :
    Stage r (A.H n) where
  Q := δ.Q
  group := inferInstance
  π := δ.π
  flag := δ.flag
  sep := (δ.orders false).separates
  sectionH := ⟨surjInv (QuotientGroup.mk'_surjective _),
    rightInverse_surjInv (QuotientGroup.mk'_surjective _)⟩
  charts rev :=
    letI := (δ.orders rev).order
    letI := (δ.orders rev).left
    letI := (δ.orders rev).right
    chart hl h.kernel_eq (δ.orders rev).cmp

theorem invariantRings : InvariantRings := by
  intro G _ _ A p _ D _ r hl
  choose δ h using fun n => complete hl A (Nat.zero_le n)
  let M (n : ℕ) := stage hl (δ n) (h n)
  refine ⟨(filtration A).tower hl,M,(filtration A).restricts_of hl M ?_⟩
  intro n rev d hd hh
  exact ⟨hh,(h n).layers rev hd hh⟩

end OS

/-- Simultaneous two-sided Novikov restriction for all finite families. -/
theorem okunSchreve : OkunSchreve :=
  Ordered.okunSchreve_of_invariantRings OS.invariantRings

end TwoLink.Algebra.Published
