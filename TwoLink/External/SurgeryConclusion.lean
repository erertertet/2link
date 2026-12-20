module

public import TwoLink.External.SurgeryFinite
public import TwoLink.External.ExteriorConnected
public import TwoLink.External.CapEndsProof
public import TwoLink.External.UncapSlice

/-!
# The two geometric endpoints of the surgery proof

The initial filling has an extending homomorphism on its exterior.
The intervening circle surgeries, sphere surgeries, and capping operations
are all constructions. For the last step it suffices to have a smooth
Euclidean chart off a point of the outgoing end.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Ambient TwoLink.Algebra SurgerySpace

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m}

/-- The required extension concerns the particular prime projection.
The fundamental group of the filling exterior may be larger. -/
structure InitialFilling (L : TwoLink m) where
  x : L.Complement
  V : Cobordism (Sphere 4)
  F : V.Filling (fromSphere L)
  k : ℕ
  frame : FrameTube.Product.StableOn (inside V.region) k
  extend : FundamentalGroup F.Outside (F.bottom x) →* PrimeQuotient (L.LinkGroup x)
  bottom : extend.comp (FundamentalGroup.map F.bottom x) = primeProjection (L.LinkGroup x)

/-- Coordinate input only for the caps produced by this construction. -/
def CapChart : Prop :=
  ∀ (V : Cobordism (Sphere 4)) [Subsingleton (H₂ V.Space)],
    ∃ p : Sphere 4, Nonempty (Uncap.Patch (CapEnds.capped V) (Uncap.pole (CapEnds.capped V) p))

namespace InitialFilling

variable (v : InitialFilling L)

theorem marked (hm : 2 ≤ m) : Nonempty (StableState L v.x) := by
  have := Exterior.path_connected v.F
  have := Exterior.fg v.F (v.F.bottom v.x)
  exact mark_prime_exterior hm v.F v.frame v.x v.extend v.bottom

theorem correct (hm : 2 ≤ m) :
    ∃ w : StableState L v.x, Subsingleton (H₂ w.V.Space) := by
  obtain ⟨u⟩ := v.marked hm
  obtain ⟨w,_,hw⟩ := u.correct hm
  exact ⟨w,hw⟩

include v in
theorem slice (hm : 2 ≤ m) (chart : CapChart) : SmoothlySlice L := by
  obtain ⟨w,hw⟩ := v.correct hm
  obtain ⟨p,⟨c⟩⟩ := chart w.V
  exact Uncap.slice_of_patch w.F c

end InitialFilling

end TwoLink.External

namespace TwoLink

open External

/-- The geometric reduction for the common prime quotient, with both
endpoints displayed and no extra assumptions on the surgery steps. -/
theorem every_two_link_is_slice_of_filling
    (initial : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, Nonempty (InitialFilling L))
    (chart : CapChart) {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L := by
  obtain ⟨v⟩ := initial hm L
  exact v.slice hm chart

theorem any_two_links_are_concordant_of_filling
    (initial : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, Nonempty (InitialFilling L))
    (chart : CapChart) {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) : Concordant L K :=
  concordant_of_slice hm (every_two_link_is_slice_of_filling initial chart hm L)
    (every_two_link_is_slice_of_filling initial chart hm K)

end TwoLink
