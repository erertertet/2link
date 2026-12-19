module

public import TwoLink.Stallings
public import TwoLink.FiniteExtension

/-!
# A group satisfying Cochran's sufficient conditions

The two recent group-theoretic results enter as explicit propositions.
We use the length bound on a projective resolution to prove vanishing of
the required homology groups, including with mod-two coefficients.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

open CategoryTheory CategoryTheory.Limits

/-- Integral cohomological dimension at most two. -/
def CdLETwo (P : Type) [Group P] : Prop :=
  ∃ R : ProjectiveResolution (Rep.trivial ℤ P ℤ), ∀ n : ℕ, 2 < n → IsZero (R.complex.X n)

/-- The conclusion used from Tursunbaev and Ignatev, Theorem 1.1. -/
def StrongParafree : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P],
    Parafree m P → H2Zero P ∧ CdLETwo P

/-- The part of Fisher and Sánchez-Peralta, Corollary 4.9, used below.
The last clause expresses coherence. -/
def ParafreeCoherence : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P], Parafree m P → H2Zero P →
    CdLETwo P → ∀ S : Subgroup P, Group.FG S → Group.IsFinitelyPresented S

/-- The finite presentation consequence that the slicing proof needs. -/
def ParafreePresentation : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P], Parafree m P → Group.IsFinitelyPresented P

theorem presentation_of_coherence (sp : StrongParafree) (coh : ParafreeCoherence) :
    ParafreePresentation := by
  intro m P _ _ hp
  obtain ⟨h₂,cd⟩ := sp m P hp
  let e : (⊤ : Subgroup P) ≃* P := Subgroup.topEquiv
  have hfg : Group.FG (⊤ : Subgroup P) := Group.fg_of_surjective
    (f := e.symm.toMonoidHom) e.symm.surjective
  have := coh m P hp h₂ cd ⊤ hfg
  exact Group.IsFinitelyPresented.equiv e

/-- A group mapping onto ℤ with free kernel. The basis can be infinite. -/
def FreeByCyclic (W : Type) [Group W] : Prop :=
  ∃ χ : W →* Multiplicative ℤ, Function.Surjective χ ∧
    ∃ I : Type, Nonempty (χ.ker ≃* FreeGroup I)

/-- The finite-index consequence of the second part of Theorem 1.1 of
Tursunbaev and Ignatev, forgetting normality and the prime-power index. -/
def VirtualFibering : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P] [Nontrivial P], Parafree m P →
    ∃ W : Subgroup P, W.FiniteIndex ∧ FreeByCyclic W

/-- The consequence of Feighn and Handel (1999), Theorem 1.1, for finitely
generated groups in the automorphism case. -/
def FeighnHandel : Prop :=
  ∀ (W : Type) [Group W] [Group.FG W], FreeByCyclic W → Group.IsFinitelyPresented W

theorem presentation_of_fibering (vf : VirtualFibering) (fh : FeighnHandel) :
    ParafreePresentation := by
  intro m P _ _ hp
  cases subsingleton_or_nontrivial P with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨W,hW,hf⟩ := vf m P hp
    have := fh W hf
    exact fp_of_finite_index W

variable {P : Type} [Group P]

/-- The coefficient module is arbitrary. In particular, it can be ℤ/2. -/
theorem CdLETwo.vanish (h : CdLETwo P) (A : Rep ℤ P) {n : ℕ} (hn : 2 < n) :
    Subsingleton (groupHomology A n) := by
  obtain ⟨R,hR⟩ := h
  apply ModuleCat.isZero_iff_subsingleton.mp
  refine IsZero.of_iso ?_ (groupHomologyIso A n R)
  exact ShortComplex.isZero_homology_of_isZero_X₂
    ((R.complex.coinvariantsTensorObj A).sc n)
    (((Rep.coinvariantsTensor ℤ P).obj A).map_isZero (hR n hn))

/-- A finitely generated group with a normally generating tuple whose
images form a basis in the abelianization, and with trivial H₂. -/
structure Meridional (m : ℕ) (G : Type) [Group G] : Prop where
  fg : Group.FG G
  generators : ∃ μ : Fin m → G, Subgroup.normalClosure (Set.range μ) = ⊤ ∧ AbelianBasis μ
  h₂ : H2Zero G

/-- Group hypotheses of Cochran's Theorem 3.6, with normal rank at most m
and abelianization of rank m, which together say the weight is exactly m. -/
structure SlicingGroup (m : ℕ) (P : Type) [Group P] : Prop where
  fp : Group.IsFinitelyPresented P
  normalGenerators : ∃ ν : Fin m → P, Subgroup.normalClosure (Set.range ν) = ⊤
  ab : Nonempty (Group.Abelianization (FreeGroup (Fin m)) ≃* Group.Abelianization P)
  h₂ : H2Zero P
  h₃ : Subsingleton (groupHomology (Rep.trivial ℤ P (ZMod 2)) 3)
  h₄ : Subsingleton (groupHomology (Rep.trivial ℤ P ℤ) 4)

/-- Applying the explicit group-theoretic inputs to the residual quotient. -/
theorem slicingGroup_of_meridional (sp : StrongParafree) (fp : ParafreePresentation)
    {m : ℕ} {G : Type} [Group G] (hG : Meridional m G) :
    SlicingGroup m (ResidualQuotient G) := by
  obtain ⟨μ,hμ,hab⟩ := hG.generators
  have := hG.fg
  have hp := parafree_of_homology hab hG.h₂
  obtain ⟨h₂,cd⟩ := sp m _ hp
  exact {
    fp := fp m _ hp
    normalGenerators := ⟨_, normal_generators_map hμ (QuotientGroup.mk'_surjective (residual G))⟩
    ab := hp.abelianization
    h₂ := h₂
    h₃ := cd.vanish _ (by decide)
    h₄ := cd.vanish _ (by decide)
  }

end TwoLink.Algebra
