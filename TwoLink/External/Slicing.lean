module

public import TwoLink.ParafreeProof.Slice
public import TwoLink.External.Cochran
public import TwoLink.External.ComplementConnected
public import TwoLink.External.Hurewicz
public import TwoLink.External.Novikov

/-!
# Slicing using only the trace for the chosen quotient

The marked meridians used for surgery serve as the generators of the
complement group. A single tube supplies connectivity and finite generation.
The only homology calculation needed for this complement is in degree two.
The two uses of the Hopf sequence share the same input.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Algebra TwoLink.Ambient

variable {m : ℕ} {L : TwoLink m} {b : Sphere 2} {o : Orientation₂}

theorem markedComplement (hm : 2 ≤ m) (T : ProductTube L)
    (h₂ : Subsingleton (H₂ L.Complement)) (seq : Hurewicz.HopfSequence b o)
    (x : L.Complement) {μ : Fin m → L.LinkGroup x} (mark : Marking μ) :
    Meridional m (L.LinkGroup x) := by
  have := T.connected hm
  exact ⟨fg_of_exterior L (T.compactCore x) x,⟨μ,mark.normal,mark.basis⟩,
    h₂_zero_of_hopf (hopfSurjection_of_Hopf (Hurewicz.hopf seq)) x⟩

/-- A link-specific version. The geometry is only needed for one marked
epimorphism. The trace, the local surgeries and the relative product
theorem are still substantial geometric inputs. -/
theorem slice_of_prime_surgery
    (rings : Published.Ordered.InvariantRings)
    (seq : Hurewicz.HopfSequence b o) (hur : Hurewicz.BasedInjectivity b o)
    (ends : Cobordism.EndTheory (Sphere 4))
    (hm : 2 ≤ m) (T : ProductTube L) (h₂ : Subsingleton (H₂ L.Complement))
    (x : L.Complement) (μ : Fin m → L.LinkGroup x) (mark : Marking μ)
    (moves : LocalGeometry (fromSphere L) x)
    (trace : Target μ (primeProjection (L.LinkGroup x)) →
      Nonempty (Bordism.Construction (L := fromSphere L) (x := x) μ
        (primeProjection (L.LinkGroup x)))) : SmoothlySlice L := by
  have : SimplyConnectedSpace (Sphere 4) := simplyConnected_sphere (by decide)
  have g := markedComplement hm T h₂ seq x mark
  have os := Published.Ordered.okunSchreve_of_invariantRings rings
  have t := mark.target_of_surjective (primeProjection_surjective (L.LinkGroup x))
    (prime_slicing_group_of_expansion os hm g)
  obtain ⟨c⟩ := trace t
  obtain ⟨B,_⟩ := moves.correct (Hurewicz.hopfKernel seq) (Hurewicz.hurewiczTwo hur)
    ends t mark.basis (c.initial t)
  exact ⟨Radial.balls B⟩

end TwoLink.External
