module

public import TwoLink.External.SurgerySphere
public import TwoLink.External.SingularSphere
public import TwoLink.External.Thom

/-!
# Framed representatives of all ambient two-dimensional classes

For the concrete prime quotient, injectivity on abelianization and
vanishing of the group's second homology hold for every link. Thus the
relative cocycle argument and Hopf's theorem both apply to the same
marked exterior.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Ambient TwoLink.Algebra

variable {m : ℕ} {L : TwoLink m}

/-- A collared filling, with its exterior marked by the prime quotient. -/
abbrev PrimeState (L : TwoLink m) (x : L.Complement) :=
  MarkedState (L := fromSphere L) (x := x) (primeProjection (L.LinkGroup x))

variable {x : L.Complement}

theorem prime_inclusion_surjective (hm : 2 ≤ m)
    {V : Cobordism (Sphere 4)} (F : V.Filling (fromSphere L)) [PathConnectedSpace F.Outside]
    (h : F.Marked (x := x) (primeProjection (L.LinkGroup x))) :
    Function.Surjective (push 2 F.inclusion) := by
  obtain ⟨μ,_,hb⟩ := (linkGroup_meridional hm L x).generators
  exact Thom.surjective hm F h (primeProjection_abelianization hb).1

/-- In every marked state, every class admits a smooth sphere in the
interior of the exterior and a full tube there. -/
theorem prime_surgery_representative (hm : 2 ≤ m) (v : PrimeState L x)
    (z : H₂ v.val.V.Space) :
    ∃ s : v.val.F.Embedded, Nonempty (Cobordism.Filling.Tube s) ∧
      s.cls Singular.orientation₂ = z := by
  let _ := v.val.connected
  have hp := (prime_quotient_is_slicing_group hm L x).h₂
  obtain ⟨s,ht,he,_⟩ := surgery_sphere Singular.orientation₂ v.property hp v.val.framing z
    (prime_inclusion_surjective hm v.val.F v.property z)
  exact ⟨s,ht,he⟩

end TwoLink.External
