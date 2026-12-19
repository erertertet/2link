module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth concordance of 2-links in the 4-sphere

The 2 in “2-link” is the dimension of each sphere. The number of components
is a separate parameter `m`. We describe a map out of a finite disjoint union
by its restrictions to the components, with pairwise disjoint images.

`TwoLink.Problem` prescribes the endpoint embeddings exactly.
`TwoLink.GeometricProblem` prescribes only their images in the 4-sphere.
-/

@[expose] public section

open Manifold
open scoped ContDiff Manifold unitInterval

/-- The unit sphere Sᵈ in ℝᵈ⁺¹, with its standard smooth structure. -/
abbrev TwoLink.Sphere (d : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

open TwoLink (Sphere)

/-- An ordered, parametrized smooth embedding of m copies of S² into S⁴. -/
structure TwoLink (m : ℕ) where
  component : Fin m → Sphere 2 → Sphere 4
  smoothEmbedding : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (component i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (component i)) (Set.range (component j))

namespace TwoLink

variable {m : ℕ}

/-- A smooth concordance with the prescribed maps at its two ends.
The interior misses both boundary levels. The height of an interior point
is otherwise unrestricted, so the embedding need not preserve levels. -/
structure Concordance (L₀ L₁ : TwoLink m) where
  cylinder : Fin m → Sphere 2 × I → Sphere 4 × I
  smoothEmbedding : ∀ i, IsSmoothEmbedding
    ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ (cylinder i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (cylinder i)) (Set.range (cylinder j))
  bottom : ∀ i x, cylinder i (x, 0) = (L₀.component i x, 0)
  top : ∀ i x, cylinder i (x, 1) = (L₁.component i x, 1)
  interior : ∀ i x t, t ∈ Set.Ioo (0 : I) 1 → (cylinder i (x, t)).2 ∈ Set.Ioo (0 : I) 1

/-- There exists a smooth concordance between the two links. -/
def Concordant (L₀ L₁ : TwoLink m) : Prop :=
  Nonempty (Concordance L₀ L₁)

/-- The product cylinders give a concordance from any link to itself. -/
theorem Concordant.refl (L : TwoLink m) : Concordant L L := by
  refine ⟨{
    cylinder := fun i => Prod.map (L.component i) id
    smoothEmbedding := fun i => (L.smoothEmbedding i).prodMap IsSmoothEmbedding.id
    disjoint := ?_
    bottom := fun _ _ => rfl
    top := fun _ _ => rfl
    interior := fun _ _ _ ht => ht
  }⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.mp (L.disjoint hij) ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst hq⟩

/-- The question for a fixed number of components, e.g. `ProblemFor 2`. -/
def ProblemFor (m : ℕ) : Prop :=
  ∃ L₀ L₁ : TwoLink m, ¬ Concordant L₀ L₁

/-- Do there exist two non-concordant smooth 2-links with the same
number of components, each having at least two components? -/
def Problem : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ProblemFor m

/-- The subset of S⁴ occupied by a link, forgetting labels and parametrizations. -/
def carrier (L : TwoLink m) : Set (Sphere 4) :=
  ⋃ i, Set.range (L.component i)

/-- Allow any choice of labels and parametrizations at either end. -/
def GeometricallyConcordant (L₀ L₁ : TwoLink m) : Prop :=
  ∃ A B : TwoLink m, A.carrier = L₀.carrier ∧ B.carrier = L₁.carrier ∧ Concordant A B

/-- The existence question for links viewed as subsets of S⁴. -/
def GeometricProblem : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∃ L₀ L₁ : TwoLink m, ¬ GeometricallyConcordant L₀ L₁

theorem GeometricProblem.toProblem (h : GeometricProblem) : Problem := by
  obtain ⟨m, hm, L₀, L₁, hL⟩ := h
  exact ⟨m, hm, L₀, L₁, fun hc => hL ⟨L₀, L₁, rfl, rfl, hc⟩⟩

end TwoLink
