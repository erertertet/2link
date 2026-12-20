import TwoLink

/-!
Run with `lake env lean checks/SliceDependencies.lean`.
The signatures show the external inputs. The axiom reports detect
additional assumptions inside the proof terms, including sorryAx.
-/

#check TwoLink.Algebra.theorem_1_1
#check TwoLink.Algebra.prime_slicing_group
#check TwoLink.every_two_link_is_slice_of_expansion
#check TwoLink.any_two_links_are_concordant_of_expansion
#check TwoLink.every_two_link_is_slice
#check TwoLink.any_two_links_are_concordant
#check TwoLink.no_nonconcordant_pair

#print axioms TwoLink.Algebra.lemma_3_1
#print axioms TwoLink.Algebra.theorem_1_1
#print axioms TwoLink.Algebra.parafree_presentation
#print axioms TwoLink.Algebra.cover_construction
#print axioms TwoLink.Algebra.prime_slicing_group
#print axioms TwoLink.every_two_link_is_slice_of_expansion
#print axioms TwoLink.any_two_links_are_concordant_of_expansion
#print axioms TwoLink.every_two_link_is_slice
#print axioms TwoLink.any_two_links_are_concordant
#print axioms TwoLink.no_nonconcordant_pair
#print axioms TwoLink.no_geometrically_nonconcordant_pair
