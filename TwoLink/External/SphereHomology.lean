module

public import TwoLink.External.HurHopf
public import TwoLink.External.SphereNull

/-!
# Second homology of higher spheres

The collapsed triangle represents every class up to composition with a
sphere map. In dimension greater than two every such map is nullhomotopic.
This proof does not need an orientation isomorphism for the two-sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Ambient

theorem sphere_h₂_zero {n : ℕ} (hn : 2 < n) : Subsingleton (H₂ (Sphere n)) := by
  have : SimplyConnectedSpace (Sphere n) := simplyConnected_sphere hn.le
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sphere n))
  let e := MulEquiv.refl (FundamentalGroup (Sphere n) p)
  have zero (z : H₂ (Sphere n)) : z = 0 := by
    obtain ⟨g,hg⟩ := Hur.kernel_sphere e z (Hur.hopf_trivial e z)
    obtain ⟨y,⟨h⟩⟩ := sphere_null hn g
    rw [← hg,push_homotopy 2 h,Hurewicz.const_zero]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

end TwoLink.External
