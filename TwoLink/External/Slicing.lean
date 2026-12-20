module

public import TwoLink.ParafreeProof.Slice
public import TwoLink.External.Cochran
public import TwoLink.External.ComplementWinding
public import TwoLink.External.Hurewicz
public import TwoLink.External.Novikov

/-!
# Slicing using only the trace for the chosen quotient

A single product tube supplies all the group hypotheses, including
the integral basis for any normally generating tuple of the right size.
The Hopf and Hurewicz inputs here concern the surgery trace.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Algebra TwoLink.Ambient

variable {m : ℕ} {L : TwoLink m} {b : Sphere 2} {o : Orientation₂}

/-- A link-specific version. The geometry is only needed for one marked
epimorphism. The trace, the local surgeries and the relative product
theorem are still substantial geometric inputs. -/
theorem slice_of_prime_surgery
    (rings : Published.Ordered.InvariantRings)
    (seq : Hurewicz.HopfSequence b o) (hur : Hurewicz.BasedInjectivity b o)
    (ends : Cobordism.EndTheory (Sphere 4))
    (hm : 2 ≤ m) (T : ProductTube L)
    (x : L.Complement) (μ : Fin m → L.LinkGroup x)
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤)
    (moves : LocalGeometry (fromSphere L) x)
    (trace : Target μ (primeProjection (L.LinkGroup x)) →
      Nonempty (Bordism.Construction (L := fromSphere L) (x := x) μ
        (primeProjection (L.LinkGroup x)))) : SmoothlySlice L := by
  have : SimplyConnectedSpace (Sphere 4) := simplyConnected_sphere (by decide)
  have g := T.meridional hm x
  have mark : Marking μ := ⟨hn,T.basis hm hn⟩
  have os := Published.Ordered.okunSchreve_of_invariantRings rings
  have t := mark.target_of_surjective (primeProjection_surjective (L.LinkGroup x))
    (prime_slicing_group_of_expansion os hm g)
  obtain ⟨c⟩ := trace t
  obtain ⟨B,_⟩ := moves.correct (Hurewicz.hopfKernel seq) (Hurewicz.hurewiczTwo hur)
    ends t mark.basis (c.initial t)
  exact ⟨Radial.balls B⟩

end TwoLink.External
