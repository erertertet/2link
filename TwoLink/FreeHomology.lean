module

public import TwoLink.FreeBoundary
public import TwoLink.SlicingGroup
public import TwoLink.ShiftBasis

/-!
# Dimension shifting for free and free-by-cyclic groups

Apply the long exact sequence to the augmentation sequence for a free
quotient. First take the identity quotient of a free group, then use the
infinite cyclic quotient of the group under consideration.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace TwoLink.Algebra

variable {G Q I : Type} [Group G] [Group Q]

/-- Dimension shifting for a free quotient. -/
theorem freeQuotient_shift (e : FreeGroup I ≃* Q)
    (f : G →* Q) (hf : Function.Surjective f) (A : Type) [AddCommGroup A] (n : ℕ)
    (h₁ : Subsingleton (groupHomology (Rep.trivial ℤ f.ker (I →₀ A)) n))
    (h₂ : Subsingleton (groupHomology (Rep.trivial ℤ f.ker A) (n+1))) :
    Subsingleton (groupHomology (Rep.trivial ℤ G A) (n+1)) := by
  have hx := FreeBoundary.shortExact e A f hf
  have hm := groupHomology.mono_δ_of_isZero hx n
    (ModuleCat.isZero_iff_subsingleton.mpr ((Orbit.ofQuot f hf).vanish A h₂))
  have hi := (ModuleCat.mono_iff_injective _).mp hm
  have : Subsingleton (groupHomology (FreeBoundary.seq e A f hf).X₁ n) :=
    (Orbit.ofQuot f hf).vanish _ h₁
  exact hi.subsingleton

/-- Free groups, including those on infinite sets, have no higher homology
with trivial coefficients. -/
theorem free_homology (e : FreeGroup I ≃* G) (A : Type) [AddCommGroup A] (n : ℕ) :
    Subsingleton (groupHomology (Rep.trivial ℤ G A) (n+2)) := by
  have : Subsingleton (MonoidHom.id G).ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  apply freeQuotient_shift e (MonoidHom.id G) Function.surjective_id A (n+1)
  · exact ModuleCat.isZero_iff_subsingleton.mp
      (isZero_groupHomology_succ_of_subsingleton _ n)
  · exact ModuleCat.isZero_iff_subsingleton.mp
      (isZero_groupHomology_succ_of_subsingleton _ (n+1))

theorem FreeByCyclic.vanish (h : FreeByCyclic G)
    (A : Type) [AddCommGroup A] (n : ℕ) :
    Subsingleton (groupHomology (Rep.trivial ℤ G A) (n+3)) := by
  obtain ⟨χ, hχ, I, ⟨e⟩⟩ := h
  apply freeQuotient_shift (FreeGroup.mulEquivIntOfUnique (α := Unit)) χ hχ A (n+2)
  · exact free_homology e.symm _ n
  · exact free_homology e.symm _ (n+1)

theorem ShiftBasis.freeByCyclic {C A : Type} (D : ShiftBasis G C A) : FreeByCyclic G := by
  refine ⟨D.χ, ?_, TailIndex C A, ⟨(MulEquiv.ofBijective _ D.free).symm⟩⟩
  intro k
  exact ⟨D.t ^ k.toAdd, Cyclic.height_pow D.ht _⟩

end TwoLink.Algebra
