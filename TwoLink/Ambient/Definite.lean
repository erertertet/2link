module

public import TwoLink.Ambient.CoverForms

/-!
# Theorem D, the nilpotent assertion of Lemma 7.1

The geometric input is the scalar de Rham complex with its integral,
ordinary periods and pullback to a connected simply connected cover.
There is no hypothesis about matrix connections, representations, or
higher nilpotent quotients in these data.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra

variable {G H : Type} [Group G] [AddCommGroup H] [Module ℝ H] {m : ℕ}
    {μ : Fin m → G} {Q : Intersection H}

/-- The scalar differential-form data used for a marked group and a form.
The cover complex needs no nonzero integral. Its functional may be zero. -/
structure DeRham (μ : Fin m → G) (Q : Intersection H) where
  Ω : Type
  [forms : Ring Ω]
  [tf : IsAddTorsionFree Ω]
  Ω' : Type
  [upstairs : Ring Ω']
  base : Calculus Ω
  scalar : base.Scalar
  pairing : base.Cohomology Q
  per : Fin m → Ω →+ ℝ
  full : base.FullPeriods per
  cover : Calculus Ω'
  primitives : cover.Primitives ℝ
  action : Calculus.Deck primitives G
  lift : Calculus.PeriodCover base action μ per

/-- Realization of *all* skew linear terms, for every matrix size and
every positive truncation order. -/
theorem DeRham.lifts (M : DeRham μ Q) (hQ : Definite Q) : JetLifts ℝ μ := by
  let _ := M.forms
  let _ := M.tf
  let _ := M.upstairs
  intro n hn N B hB
  obtain ⟨a,ha,hs,hd,hp⟩ := M.full.skew M.scalar hB
  obtain ⟨α,hα⟩ := Calculus.solve (M.pairing.exactTrace M.scalar hQ N) ha hs hd n hn
  obtain ⟨J,hJ⟩ := (M.lift.matrix N).realize hn hd hα
  exact ⟨J,fun i => (hJ i).trans (hp i)⟩

/-- Lemma 7.1 for a marked group with scalar geometric data. In particular
this lemma is independent of all parafree-group hypotheses. -/
theorem definite_test (dim : Magnus.DimensionTheorem) (M : DeRham μ Q)
    (hQ : Definite Q) (hμ : AbelianBasis μ) : NilTest μ :=
  (M.lifts hQ).test dim hμ

end TwoLink.Ambient
