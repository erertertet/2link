module

public import TwoLink.ParafreeProof.Cover

/-!
# Slicing via the common finite-p residual quotient

This route needs the two published matrix results and the topological
inputs only. In particular it does not assume the parafree conjecture,
a dimension theorem for free groups, or a coherence theorem.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {m : ℕ} {G : Type} [Group G]

theorem nontrivial_fin (hm : 2 ≤ m) : Nontrivial (Fin m) :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

theorem prime_covers (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hm : 2 ≤ m) [Group.FG G] {μ : Fin m → G} (hab : AbelianBasis μ) (h₂ : H2Zero G) :
    CoverPair (PrimeQuotient G) := by
  have := nontrivial_fin hm
  let v := primeProjection G ∘ μ
  have he : FreeGroup.lift v = primeMark μ := by
    apply FreeGroup.ext_hom
    intro i
    simp [v,primeMark]
  have h1 : AbelianBasis v := by
    rw [AbelianBasis,he]
    exact primeMark_abelianization hab
  apply shift_pair jz os h1
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [he]
    exact primeMark_compare hab h₂
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    exact primeQuotient_residuallyP hab h₂

theorem prime_slicing_group (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (hm : 2 ≤ m) (g : Meridional m G) : SlicingGroup m (PrimeQuotient G) := by
  have := g.fg
  obtain ⟨μ,hn,hab⟩ := g.generators
  obtain ⟨fp,h₂,high⟩ := (prime_covers jz os hm hab g.h₂).consequences
  exact ⟨fp,⟨_,normal_generators_map hn (primeProjection_surjective G)⟩,
    ⟨MulEquiv.ofBijective _ (primeMark_abelianization hab)⟩,h₂,high (ZMod 2) 0,high ℤ 1⟩

end TwoLink.Algebra

namespace TwoLink

open TwoLink.Algebra

theorem slice_of_published (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (top : ComplementFacts) (cochran : CochranCriterion)
    {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L := by
  obtain ⟨x,g⟩ := top m hm L
  exact cochran m hm L x _ _ (primeProjection_surjective _) (prime_slicing_group jz os hm g)

theorem concordant_of_published (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (top : ComplementFacts) (cochran : CochranCriterion) (glue : PunctureAndGlue)
    {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) : Concordant L K :=
  glue m hm L K (slice_of_published jz os top cochran hm L)
    (slice_of_published jz os top cochran hm K)

theorem not_problem_of_published (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (top : ComplementFacts) (cochran : CochranCriterion) (glue : PunctureAndGlue) :
    ¬ Problem := by
  rintro ⟨_,hm,L,K,h⟩
  exact h (concordant_of_published jz os top cochran glue hm L K)

theorem not_geometricProblem_of_published (jz : Published.JaikinZapirain)
    (os : Published.OkunSchreve) (top : ComplementFacts) (cochran : CochranCriterion)
    (glue : PunctureAndGlue) : ¬ GeometricProblem :=
  fun h => not_problem_of_published jz os top cochran glue h.toProblem

end TwoLink
