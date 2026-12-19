import TwoLink

/-!
Run with `lake env lean checks/AmbientDependencies.lean`.
The ambient statements have their own hypotheses. The group input
in these signatures is supplied by `TwoLink.Algebra.parafree_input`
given the two published results used for the sphere case.
-/

#check TwoLink.Algebra.parafree_input
#check TwoLink.Ambient.theoremC
#check TwoLink.Ambient.theoremC_marked
#check TwoLink.Ambient.theoremD_definite

#print axioms TwoLink.Algebra.parafree_input
#print axioms TwoLink.Ambient.theoremC
#print axioms TwoLink.Ambient.theoremC_marked
#print axioms TwoLink.Ambient.theoremD_definite
