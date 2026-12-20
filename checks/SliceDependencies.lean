import TwoLink

/-!
Run with `lake env lean checks/SliceDependencies.lean`.
The first two examples enforce the unconditional statements. The reports
also cover the older reductions with explicit inputs.
-/

-- These assignments check the complete types, including implicit parameters.
example : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, TwoLink.SmoothlySlice L :=
  @TwoLink.every_two_link_is_slice

example : ∀ {m : ℕ}, 2 ≤ m → ∀ L K : TwoLink m, TwoLink.Concordant L K :=
  @TwoLink.any_two_links_are_concordant

#check TwoLink.every_two_link_is_slice
#check TwoLink.any_two_links_are_concordant
#print axioms TwoLink.every_two_link_is_slice
#print axioms TwoLink.any_two_links_are_concordant
#print axioms TwoLink.no_nonconcordant_pair
#print axioms TwoLink.no_geometrically_nonconcordant_pair

-- Intermediate steps and the shorter proof assuming Cochran's criterion.
#check TwoLink.prime_quotient_is_slicing_group
#check TwoLink.exists_slicing_quotient
#check TwoLink.concordant_of_slice
#check TwoLink.every_two_link_is_slice_of_cochran
#check TwoLink.any_two_links_are_concordant_of_cochran
#print axioms TwoLink.prime_quotient_is_slicing_group
#print axioms TwoLink.exists_slicing_quotient
#print axioms TwoLink.concordant_of_slice
#print axioms TwoLink.every_two_link_is_slice_of_cochran
#print axioms TwoLink.any_two_links_are_concordant_of_cochran

-- Earlier reductions.
#check TwoLink.Algebra.theorem_1_1
#check TwoLink.Algebra.prime_slicing_group
#check TwoLink.every_two_link_is_slice_of_expansion
#check TwoLink.any_two_links_are_concordant_of_expansion
#check TwoLink.every_two_link_is_slice_of_inputs
#check TwoLink.any_two_links_are_concordant_of_inputs
#check TwoLink.no_nonconcordant_pair_of_inputs

#print axioms TwoLink.Algebra.lemma_3_1
#print axioms TwoLink.Algebra.theorem_1_1
#print axioms TwoLink.Algebra.parafree_presentation
#print axioms TwoLink.Algebra.cover_construction
#print axioms TwoLink.Algebra.prime_slicing_group
#print axioms TwoLink.every_two_link_is_slice_of_expansion
#print axioms TwoLink.any_two_links_are_concordant_of_expansion
#print axioms TwoLink.every_two_link_is_slice_of_inputs
#print axioms TwoLink.any_two_links_are_concordant_of_inputs
#print axioms TwoLink.no_nonconcordant_pair_of_inputs
#print axioms TwoLink.no_geometrically_nonconcordant_pair_of_inputs
