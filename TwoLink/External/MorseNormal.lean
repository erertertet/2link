module

public import TwoLink.External.MorseCritical
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The signed quadratic model of a Morse critical point
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

abbrev ModelSpace (n k : ℕ) := E k × E (n-k)

structure Normal (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (x : X) where
  index : ℕ
  le : index ≤ n
  e : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,ModelSpace n index) X (ModelSpace n index) ∞
  mem : x ∈ e.source
  zero : e x = 0
  formula : ∀ z ∈ e.source, f z = f x + ‖(e z).2‖^2 - ‖(e z).1‖^2

namespace Normal

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    {f : X → ℝ} {x : X} (N : Normal n f x)

lemma target_zero : (0 : ModelSpace n N.index) ∈ N.e.target :=
  N.zero ▸ N.e.map_source N.mem

lemma inv_zero : N.e.symm 0 = x := by
  rw [← N.zero]
  exact N.e.left_inv N.mem

lemma inv_formula {v : ModelSpace n N.index} (hv : v ∈ N.e.target) :
    f (N.e.symm v) = f x + ‖v.2‖^2 - ‖v.1‖^2 := by
  erw [N.formula (N.e.symm v) (N.e.map_target hv),N.e.right_inv hv]

end Normal
end TwoLink.External.Morse
