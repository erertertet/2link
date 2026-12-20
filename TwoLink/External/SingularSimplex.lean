module

public import TwoLink.Ambient.Homology

/-!
# Topological simplices and faces

These are the finite-dimensional standard simplices of the singular
simplicial set, with the universe lifts removed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Convexity

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))

abbrev Simplex (n : ℕ) (X : Type) [TopologicalSpace X] := C(Delta n, X)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def incl (i : Fin (n+2)) : C(Delta n, Delta (n+1)) :=
  ⟨_,StdSimplex.continuous_map ℝ i.succAbove⟩

lemma incl_apply (i : Fin (n+2)) (x : Delta n) :
    incl i x = StdSimplex.map i.succAbove x := rfl

@[simp] lemma incl_single (i : Fin (n+2)) (j : Fin (n+1)) :
    incl i (StdSimplex.single j) = StdSimplex.single (i.succAbove j) :=
  StdSimplex.map_single _ _

def face (σ : Simplex (n+1) X) (i : Fin (n+2)) : Simplex n X :=
  σ.comp (incl i)

lemma face_apply (σ : Simplex (n+1) X) (i : Fin (n+2)) (x : Delta n) :
    face σ i x = σ (incl i x) := rfl

end TwoLink.Singular
