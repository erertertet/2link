module

public import TwoLink.CharacterDetection
public import TwoLink.Transfer
public import TwoLink.Reduction

/-!
# The direct finite-cover route to the concordance reduction

This is the conclusion of Appendix A of the note. It needs neither
coherence theorem nor a bound on the cohomological dimension of P.
The remaining cover construction is an explicit input.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

/-- A cyclic cover of a p-power index subgroup, with its two tails
and finite core. The detection condition involves only a finite target. -/
def HasShiftCover (P : Type) [Group P] (p : ℕ) : Prop :=
  ∃ (W : Subgroup P) (r : ℕ), W.index = p ^ r ∧
    ∃ (C A : Type) (_ : Finite C) (_ : Finite A) (D : ShiftBasis W C A),
      D.Detects (ZMod p)

structure CoverPair (P : Type) [Group P] : Prop where
  two : HasShiftCover P 2
  three : HasShiftCover P 3

variable {P : Type} [Group P]

theorem CoverPair.consequences [Group.FG P] (h : CoverPair P) :
    Group.IsFinitelyPresented P ∧ H2Zero P ∧
    ∀ (B : Type) [AddCommGroup B] (n : ℕ),
      Subsingleton (groupHomology (Rep.trivial ℤ P B) (n+3)) := by
  obtain ⟨S,i,hi,C,A,_,_,D,hD⟩ := h.two
  obtain ⟨T,j,hj,C',A',_,_,D',hD'⟩ := h.three
  have : S.FiniteIndex := ⟨hi ▸ pow_ne_zero _ (by decide)⟩
  have : T.FiniteIndex := ⟨hj ▸ pow_ne_zero _ (by decide)⟩
  have : Group.IsFinitelyPresented S := D.finitelyPresented
  have cop : S.index.Coprime T.index := by
    rw [hi,hj]
    exact ((show Nat.Coprime 2 3 by decide).pow_left i).pow_right j
  refine ⟨fp_of_finite_index S, ?_, ?_⟩
  · exact vanish_of_coprime_covers S T cop ℤ
      (D.h₂_of_mod (by decide) hD) (D'.h₂_of_mod (by decide) hD')
  · intro B _ n
    exact vanish_of_coprime_covers S T cop B
      (D.freeByCyclic.vanish B n) (D'.freeByCyclic.vanish B n)

theorem slicingGroup_of_covers {m : ℕ} {G : Type} [Group G] (hG : Meridional m G)
    (h : CoverPair (ResidualQuotient G)) : SlicingGroup m (ResidualQuotient G) := by
  obtain ⟨μ,hμ,hab⟩ := hG.generators
  have := hG.fg
  have hp := parafree_of_homology hab hG.h₂
  obtain ⟨fp,h₂,high⟩ := h.consequences
  exact {
    fp := fp
    normalGenerators := ⟨_, normal_generators_map hμ (QuotientGroup.mk'_surjective (residual G))⟩
    ab := hp.abelianization
    h₂ := h₂
    h₃ := high (ZMod 2) 0
    h₄ := high ℤ 1
  }

/-- The cover existence question for precisely the quotients needed here. -/
def CoverConstruction : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (G : Type) [Group G], Meridional m G → CoverPair (ResidualQuotient G)

end TwoLink.Algebra

namespace TwoLink

open TwoLink.Algebra

theorem slice_of_covers (top : ComplementFacts) (covers : CoverConstruction)
    (cochran : CochranCriterion) {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    SmoothlySlice L := by
  obtain ⟨x,hG⟩ := top m hm L
  exact cochran m hm L x _ _ (QuotientGroup.mk'_surjective (residual (L.LinkGroup x)))
    (slicingGroup_of_covers hG (covers m hm _ hG))

/-- The four remaining inputs for this route are stated as propositions. -/
theorem no_nonconcordant_pair_of_covers (top : ComplementFacts) (covers : CoverConstruction)
    (cochran : CochranCriterion) (glue : PunctureAndGlue) : ¬ Problem := by
  rintro ⟨m,hm,L₀,L₁,h⟩
  exact h (glue m hm L₀ L₁ (slice_of_covers top covers cochran hm L₀)
    (slice_of_covers top covers cochran hm L₁))

theorem no_geometrically_nonconcordant_pair_of_covers (top : ComplementFacts) (covers : CoverConstruction)
    (cochran : CochranCriterion) (glue : PunctureAndGlue) : ¬ GeometricProblem :=
  fun h => no_nonconcordant_pair_of_covers top covers cochran glue h.toProblem

end TwoLink
