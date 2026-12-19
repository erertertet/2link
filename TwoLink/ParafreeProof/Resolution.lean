module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# From projective dimension at most two to a bounded resolution

Resolve Z by two successive projective epimorphisms and use the
second kernel itself in degree two. The terms above degree two
are literally zero objects.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

open ZeroObject

namespace TwoLink.Algebra.TwoStep

variable {C : Type*} [Category* C] [Abelian C] [EnoughProjectives C]

theorem first_kernel (Z : C) (n : ℕ) (h : HasProjectiveDimensionLT Z (n+2)) :
    HasProjectiveDimensionLT (kernel (Projective.π Z)) (n+1) := by
  let p := Projective.π Z
  have hs : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel p)
  exact (hs.hasProjectiveDimensionLT_X₃_iff n (by dsimp; infer_instance)).mp h

variable (Z : C)

abbrev K := kernel (Projective.π Z)
abbrev L := kernel (Projective.π (K Z))

theorem last_projective (h : HasProjectiveDimensionLT Z 3) : Projective (L Z) :=
  projective_iff_hasProjectiveDimensionLT_one.mpr
    (first_kernel _ 0 (first_kernel Z 1 h))

def obj : ℕ → C
  | 0 => Projective.over Z
  | 1 => Projective.over (K Z)
  | 2 => L Z
  | _ + 3 => 0

def d : ∀ n : ℕ, obj Z (n+1) ⟶ obj Z n
  | 0 => Projective.π (K Z) ≫ kernel.ι (Projective.π Z)
  | 1 => kernel.ι (Projective.π (K Z))
  | _ + 2 => 0

lemma square (n : ℕ) : d Z (n+1) ≫ d Z n = 0 := by
  cases n with
  | zero =>
    change kernel.ι (Projective.π (K Z)) ≫ Projective.π (K Z) ≫ kernel.ι (Projective.π Z) = 0
    rw [← assoc,kernel.condition,zero_comp]
  | succ n => rw [d,zero_comp]

def complex : ChainComplex C ℕ := ChainComplex.of (obj Z) (d Z) (square Z)

lemma boundary (n : ℕ) : (complex Z).d (n+1) n = d Z n := ChainComplex.of_d _ _ _

lemma exact₁ : (ShortComplex.mk _ _ (square Z 0)).Exact := by
  let p := Projective.π (K Z)
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  let T := ShortComplex.mk _ _ (square Z 0)
  let φ : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι (Projective.π Z))
    (by exact (id_comp (kernel.ι p)).trans (comp_id (kernel.ι p)).symm)
    (by exact id_comp (p ≫ kernel.ι (Projective.π Z)))
  have : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by exact (inferInstance : Mono (kernel.ι (Projective.π Z)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (ShortComplex.exact_kernel _)

lemma exactAt (n : ℕ) : (complex Z).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',boundary]
  match n with
  | 0 => exact exact₁ Z
  | 1 =>
    apply (ShortComplex.exact_iff_mono _ rfl).mpr
    change Mono (kernel.ι (Projective.π (K Z)))
    infer_instance
  | _+2 => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

lemma projective_obj (h : HasProjectiveDimensionLT Z 3) (n : ℕ) :
    Projective ((complex Z).X n) := by
  change Projective (obj Z n)
  match n with
  | 0 => exact Projective.projective_over _
  | 1 => exact Projective.projective_over _
  | 2 => exact last_projective Z h
  | _+3 => change Projective (0 : C); infer_instance

set_option backward.isDefEq.respectTransparency false in
def resolution (h : HasProjectiveDimensionLT Z 3) : ProjectiveResolution Z where
  complex := complex Z
  projective := projective_obj Z h
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨Projective.π Z,by
    rw [boundary Z 0,d,assoc,kernel.condition,comp_zero]⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_d_f (Projective.π Z),by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp; exact (boundary Z 0).symm) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply exactAt
      · apply ChainComplex.exactAt_succ_single_obj⟩

theorem bounded (h : HasProjectiveDimensionLT Z 3) :
    ∃ R : ProjectiveResolution Z, ∀ n : ℕ, 2 < n → IsZero (R.complex.X n) := by
  refine ⟨resolution Z h,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  exact isZero_zero C

end TwoLink.Algebra.TwoStep
