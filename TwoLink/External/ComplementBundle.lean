module

public import TwoLink.Reduction

/-!
# A tubular neighborhood before trivialization

The fibers are two-dimensional subspaces in one Euclidean space.
Each point of the link has a neighborhood carrying an orthonormal frame.
The frames need not be compatible or oriented.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

/-- An open embedding of the total space of a plane bundle over a
parametrized link, carrying the zero section to the given link. -/
structure NormalTube {m : ℕ} (L : TwoLink m) where
  plane : Fin m × Sphere 2 → Submodule ℝ (E 4)
  localFrame : ∀ x, ∃ W : Set (Fin m × Sphere 2), IsOpen W ∧ x ∈ W ∧
    ∃ F : W → (E 2 →ₗᵢ[ℝ] E 4), Continuous (fun p : W × E 2 => F p.1 p.2) ∧
      ∀ y : W, LinearMap.range (F y).toLinearMap = plane y
  chart : {p : (Fin m × Sphere 2) × E 4 // p.2 ∈ plane p.1} → Sphere 4
  isOpenEmbedding : Topology.IsOpenEmbedding chart
  zero : ∀ i x, chart ⟨((i,x),0),zero_mem _⟩ = L.component i x

end TwoLink.External
