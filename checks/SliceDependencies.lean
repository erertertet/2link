import TwoLink

/-!
Run with `lake env lean checks/SliceDependencies.lean`.
The signatures show the external inputs. The axiom reports detect
additional assumptions inside the proof terms, including sorryAx.
-/

#check TwoLink.Algebra.theorem_1_1
#check TwoLink.Algebra.prime_slicing_group
#check TwoLink.slice_of_published
#check TwoLink.concordant_of_published
#check TwoLink.not_problem_of_published

#print axioms TwoLink.Algebra.lemma_3_1
#print axioms TwoLink.Algebra.theorem_1_1
#print axioms TwoLink.Algebra.parafree_presentation
#print axioms TwoLink.Algebra.cover_construction
#print axioms TwoLink.Algebra.prime_slicing_group
#print axioms TwoLink.slice_of_published
#print axioms TwoLink.concordant_of_published
#print axioms TwoLink.not_problem_of_published
#print axioms TwoLink.not_geometricProblem_of_published
