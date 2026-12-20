module

public import Mathlib.Analysis.Complex.Circle

/-!
# Trivializing a circle cocycle on an open cover

We use the convention that `g i j` carries coordinates in chart `j`
to coordinates in chart `i`. Values away from the common domain do
not enter the hypotheses or conclusion.
-/

@[expose] public section

namespace TwoLink.External

def CircleTriviality (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
  ∀ g : ι → ι → X → Circle, (∀ i j, ContinuousOn (g i j) (U i ∩ U j)) →
    (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) →
    ∃ b : ι → X → Circle, (∀ i, ContinuousOn (b i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → g i j x * b j x = b i x

end TwoLink.External
