module

public import TwoLink.Basic
public import TwoLink.SlicingGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# From the complement group to smooth concordance

The final theorems are implications. The external results are arguments of
the theorems. The file contains no postulated axioms or admitted proofs.
-/

@[expose] public section
noncomputable section

namespace TwoLink

open TwoLink.Algebra
open scoped ContDiff

variable {m : ℕ}

/-- The actual complement in the 4-sphere. -/
abbrev Complement (L : TwoLink m) : Type := ↥(L.carrierᶜ)

/-- Fundamental group of that complement at a specified basepoint. -/
abbrev LinkGroup (L : TwoLink m) (x : L.Complement) := FundamentalGroup L.Complement x

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth disjoint fillings with a radial collar in the standard unit 5-ball.

Each map is defined in the ambient Euclidean space. Only its restriction to
the closed ball is used, and it is smooth near each point there. Compactness
and injectivity give a topological embedding on the closed ball. -/
structure SliceDisks (L : TwoLink m) where
  disk : Fin m → E 3 → E 5
  smooth : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1, ContDiffAt ℝ ∞ (disk i) x
  immersion : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1,
    Function.Injective (fderiv ℝ (disk i) x)
  inj : ∀ i, Set.InjOn (disk i) (Metric.closedBall 0 1)
  inside : ∀ i, Set.MapsTo (disk i) (Metric.ball 0 1) (Metric.ball 0 1)
  disjoint : Pairwise fun i j =>
    Disjoint (disk i '' Metric.closedBall 0 1) (disk j '' Metric.closedBall 0 1)
  collar : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i (x : Sphere 2) (r : ℝ), r ∈ Set.Icc a 1 →
    disk i (r • (x : E 3)) = r • (L.component i x : E 5)

def SmoothlySlice (L : TwoLink m) : Prop := Nonempty (SliceDisks L)

theorem SliceDisks.boundary {L : TwoLink m} (D : SliceDisks L) (i : Fin m) (x : Sphere 2) :
    D.disk i x = (L.component i x : E 5) := by
  obtain ⟨a,_,ha,h⟩ := D.collar
  simpa only [one_smul] using h i x 1 ⟨ha.le, le_rfl⟩

/-- Standard topology of link complements, including the Hopf surjection
from the second homology of the complement to that of the group. -/
def ComplementFacts : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ L : TwoLink m, ∃ x : L.Complement, Meridional m (L.LinkGroup x)

/-- The epimorphism case of Cochran's slicing criterion, including the
standard choice of parametrizations and product collars on the disks. -/
def CochranCriterion : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (L : TwoLink m) (x : L.Complement)
    (P : Type) [Group P] (q : L.LinkGroup x →* P),
    Function.Surjective q → SlicingGroup m P → SmoothlySlice L

/-- Puncture each family of 3-balls at a common standard unlink, then glue
the resulting concordances along their product collars. -/
def PunctureAndGlue : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ L₀ L₁ : TwoLink m,
    SmoothlySlice L₀ → SmoothlySlice L₁ → Concordant L₀ L₁

theorem slice_of_inputs (top : ComplementFacts) (sp : StrongParafree)
    (fp : ParafreePresentation) (cochran : CochranCriterion)
    (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L := by
  obtain ⟨x,hG⟩ := top m hm L
  exact cochran m hm L x _ _ (QuotientGroup.mk'_surjective (residual (L.LinkGroup x)))
    (slicingGroup_of_meridional sp fp hG)

theorem concordant_of_inputs (top : ComplementFacts) (sp : StrongParafree)
    (fp : ParafreePresentation) (cochran : CochranCriterion) (glue : PunctureAndGlue)
    (hm : 2 ≤ m) (L₀ L₁ : TwoLink m) : Concordant L₀ L₁ :=
  glue m hm L₀ L₁ (slice_of_inputs top sp fp cochran hm L₀)
    (slice_of_inputs top sp fp cochran hm L₁)

theorem no_nonconcordant_pair_of_coherence (top : ComplementFacts) (sp : StrongParafree)
    (coh : ParafreeCoherence) (cochran : CochranCriterion) (glue : PunctureAndGlue) :
    ¬ Problem := by
  rintro ⟨m, hm, L₀, L₁, h⟩
  exact h (concordant_of_inputs top sp (presentation_of_coherence sp coh) cochran glue hm L₀ L₁)

theorem no_geometrically_nonconcordant_pair_of_coherence (top : ComplementFacts) (sp : StrongParafree)
    (coh : ParafreeCoherence) (cochran : CochranCriterion) (glue : PunctureAndGlue) :
    ¬ GeometricProblem := fun h =>
  no_nonconcordant_pair_of_coherence top sp coh cochran glue h.toProblem

/-- A second route uses just the two parts of Tursunbaev and Ignatev,
Theorem 1.1, together with Feighn and Handel for finite presentation. -/
theorem no_nonconcordant_pair_of_fibering (top : ComplementFacts) (sp : StrongParafree)
    (vf : VirtualFibering) (fh : FeighnHandel)
    (cochran : CochranCriterion) (glue : PunctureAndGlue) : ¬ Problem := by
  rintro ⟨m, hm, L₀, L₁, h⟩
  exact h (concordant_of_inputs top sp (presentation_of_fibering vf fh) cochran glue hm L₀ L₁)

end TwoLink
