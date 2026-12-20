module

public import TwoLink.External.Complement
public import TwoLink.External.OSProof
public import TwoLink.External.PunctureBody
public import TwoLink.ParafreeProof.Slice

/-!
# A slicing quotient for every smooth two-link

The complement computation and the construction of the prime quotient
are unconditional. The last two theorems record the shorter deduction
from Cochran's epimorphism criterion.
-/

@[expose] public section

namespace TwoLink

open TwoLink.Algebra

/-- The common finite-prime quotient satisfies all of the slicing group
conditions for every choice of basepoint. -/
theorem prime_quotient_is_slicing_group {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m)
    (x : L.Complement) : SlicingGroup m (PrimeQuotient (L.LinkGroup x)) :=
  prime_slicing_group_of_expansion Published.okunSchreve hm (External.linkGroup_meridional hm L x)

/-- In particular the epimorphism in the slicing criterion exists. -/
theorem exists_slicing_quotient {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ (x : L.Complement) (P : Type) (_ : Group P) (q : L.LinkGroup x →* P),
      Function.Surjective q ∧ SlicingGroup m P := by
  obtain ⟨x⟩ := External.complement_nonempty hm L
  exact ⟨x,PrimeQuotient (L.LinkGroup x),inferInstance,primeProjection _,
    primeProjection_surjective _,prime_quotient_is_slicing_group hm L x⟩

theorem every_two_link_is_slice_of_cochran (cochran : CochranCriterion)
    {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L := by
  obtain ⟨x,P,inst,q,hq,hP⟩ := exists_slicing_quotient hm L
  exact cochran m hm L x P q hq hP

theorem any_two_links_are_concordant_of_cochran (cochran : CochranCriterion)
    {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) : Concordant L K :=
  concordant_of_slice hm (every_two_link_is_slice_of_cochran cochran hm L)
    (every_two_link_is_slice_of_cochran cochran hm K)

end TwoLink
