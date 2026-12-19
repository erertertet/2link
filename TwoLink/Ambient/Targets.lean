module

public import TwoLink.Ambient.NilTest
public import TwoLink.Covers

/-!
# Marked surgery targets

The only parafree input is local to one residual quotient. A second proof
uses the two covers of Appendix A and no general theorem on parafree groups.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra

variable {G P : Type} [Group G] [Group P] {m : ℕ} {μ : Fin m → G}

/-- The group conditions used in the relative AHSS and in π₁ surgery. -/
structure TargetGroup (P : Type) [Group P] : Prop where
  fp : Group.IsFinitelyPresented P
  h₂ : H2Zero P
  h₃ : Subsingleton (groupHomology (Rep.trivial ℤ P (ZMod 2)) 3)
  h₄ : Subsingleton (groupHomology (Rep.trivial ℤ P ℤ) 4)

/-- The two conditions relate the *actual map* to the marked meridians. -/
structure Target (μ : Fin m → G) (φ : G →* P) : Prop extends TargetGroup P where
  normal : Subgroup.normalClosure (Set.range (φ ∘ μ)) = ⊤
  basis : AbelianBasis (φ ∘ μ)

/-- The two parts of the marking on the exterior side. -/
structure Marking (μ : Fin m → G) : Prop where
  normal : Subgroup.normalClosure (Set.range μ) = ⊤
  basis : AbelianBasis μ

theorem basis_comp (φ : G →* P) (hμ : AbelianBasis μ) :
    AbelianBasis (φ ∘ μ) ↔ Function.Bijective (Group.Abelianization.map φ) := by
  have he : FreeGroup.lift (φ ∘ μ) = φ.comp (FreeGroup.lift μ) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Function.comp_apply]
  rw [AbelianBasis, he, ← Group.Abelianization.map_comp]
  exact Function.Bijective.of_comp_iff _ hμ

/-- The residual projection really induces an isomorphism in degree one. -/
theorem residual_H₁ (G : Type) [Group G] :
    Function.Bijective (Group.Abelianization.map (QuotientGroup.mk' (residual G))) := by
  let q := QuotientGroup.mk' (residual G)
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [Group.Abelianization.ker_map]
    change ((series (ResidualQuotient G) 1).comap q).map Group.Abelianization.of = ⊥
    rw [show (series (ResidualQuotient G) 1).comap q = series G 1 from
      comap_series_residual G 1, Subgroup.map_eq_bot_iff, Group.Abelianization.ker_of]
    exact le_rfl
  · intro z
    obtain ⟨y,rfl⟩ := Group.Abelianization.surjective_of _ z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (residual G) y
    exact ⟨Group.Abelianization.of x, rfl⟩

theorem Marking.residualTarget (j : Marking μ) (h : TargetGroup (ResidualQuotient G)) :
    Target μ (QuotientGroup.mk' (residual G)) :=
  ⟨h,normal_generators_map j.normal (QuotientGroup.mk'_surjective _),
    (basis_comp _ j.basis).mpr (residual_H₁ G)⟩

theorem Target.test {φ : G →* P} (t : Target μ φ) (hμ : AbelianBasis μ) : NilTest μ :=
  test_of_target hμ φ t.basis t.h₂

theorem Target.slicingGroup {φ : G →* P} (t : Target μ φ) : SlicingGroup m P :=
  ⟨t.fp,⟨_,t.normal⟩,⟨MulEquiv.ofBijective _ t.basis⟩,t.h₂,t.h₃,t.h₄⟩

theorem targetGroup_of_covers [Group.FG P] (c : CoverPair P) : TargetGroup P := by
  obtain ⟨fp,h₂,hi⟩ := c.consequences
  exact ⟨fp,h₂,hi (ZMod 2) 0,hi ℤ 1⟩

/-- Kept explicit even on the short route through the recent preprints. -/
def ParafreeInput : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P], Parafree m P → TargetGroup P

theorem input_of_strong (sp : StrongParafree) (fp : ParafreePresentation) : ParafreeInput := by
  intro m P _ _ hp
  obtain ⟨h₂,cd⟩ := sp m P hp
  exact ⟨fp m P hp,h₂,cd.vanish _ (by decide),cd.vanish _ (by decide)⟩

theorem input_of_coherence (sp : StrongParafree) (co : ParafreeCoherence) : ParafreeInput :=
  input_of_strong sp (presentation_of_coherence sp co)

theorem NilTest.target [Group.FG G] (h : NilTest μ)
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤) (pf : ParafreeInput) :
    Target μ (QuotientGroup.mk' (residual G)) :=
  Marking.residualTarget ⟨hn,h.basis⟩ (pf m _ h.parafree)

/-- The algebraic equivalence underlying Theorem C, with an arbitrary (possibly
non-surjective) map on the right. The reverse implication works without pf. -/
theorem test_iff_target [Group.FG G] (j : Marking μ) (pf : ParafreeInput) :
    NilTest μ ↔ ∃ (P : Type) (_ : Group P) (φ : G →* P), Target μ φ := by
  constructor
  · exact fun h => ⟨_,_,_,h.target j.normal pf⟩
  · rintro ⟨P,_,φ,t⟩
    exact t.test j.basis

/-- If an H₂-acyclic receiving group is known independently, the
nilpotent criterion holds for every other choice of abelianization basis. -/
theorem test_for_other_basis {ν : Fin m → G} (hμ : AbelianBasis μ)
    (hν : AbelianBasis ν) (φ : G →* P) (b : AbelianBasis (φ ∘ μ)) (h₂ : H2Zero P) :
    NilTest ν :=
  test_of_target hν φ ((basis_comp φ hν).mpr ((basis_comp φ hμ).mp b)) h₂

end TwoLink.Ambient
