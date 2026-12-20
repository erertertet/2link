module

public import TwoLink.External.EngulfThin

/-!
# The local assertions for engulfing a rectangular grid

A point may be added to an already covered compact surface. An embedded
plate may be added once its boundary is covered and its interior misses
the protected set. All previous plates can be included in the latter
as long as they have dimension at most two.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Manifold
open scoped ContDiff Manifold

def box (p : ℕ) := {x : E p | ∀ i, |x i| ≤ 1}

variable (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X]

def AddPoint : Prop :=
  ∀ K : Set X, Thin K → ∀ A : Cell X, K ⊆ range A.map →
    ∀ x : X, ∃ C : Cell X, K ∪ {x} ⊆ range C.map

def AddPlate (p : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] : Prop :=
  ∀ K : Set X, Thin K → ∀ A : Cell X, K ⊆ range A.map →
    ∀ f : E p → X,
      (∀ x, ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x) →
      (∀ x, Function.Injective (mfderiv (𝓡 p) (𝓡 5) f x)) →
      Function.Injective f →
      f '' frontier (box p) ⊆ range A.map →
      Disjoint (f '' interior (box p)) K →
      ∃ C : Cell X, K ∪ f '' box p ⊆ range C.map

end TwoLink.External.Engulf
