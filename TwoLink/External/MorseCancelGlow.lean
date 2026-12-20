module

public import TwoLink.External.MorseCancelLight
public import TwoLink.External.MorseCancelAngular

/-!
# The transverse cutoff defines an angular cutoff on the incoming sphere
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable (A : Stage f 0 3) (D : Stage f 1 2) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  (p : Sphere 0) {z : A.B.Space} {w : E 2} {δ : ℝ}

def glow (δ : ℝ) := A.light D e δ ∘ A.crossing.upper.sphereMap

lemma glow_angle (δ : ℝ) (hz : z ∈ A.home) :
    A.glow D e δ (A.angle z) = A.light D e δ z := by
  rw [glow,comp_apply,angle,A.crossing.upper.sphere_right (A.home_iff.mp hz)]

namespace Caps

variable {A : Stage f 0 3} {D : Stage f 1 2} {e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space}
  {p : Sphere 0} {z : A.B.Space} {w : E 2} {δ : ℝ}

theorem angular [T2Space X] (C : A.Caps D e p δ) :
    Angular (A.anchor D e p) (A.glow D e δ) := by
  refine ⟨C.light_smooth.comp A.crossing.upper.sphere_smooth,fun _ => A.light_bound D e δ _,
    by rw [anchor,A.glow_angle D e δ C.center_home,C.center_light],?_,?_⟩
  · intro q hq
    have hh := C.near_front (z := A.crossing.upper.sphereMap q) ⟨q,rfl⟩ hq
    rwa [cosine,angle,A.crossing.upper.sphere_left] at hh
  intro q hn hq
  let z := A.crossing.upper.sphereMap q
  have hz : z ∈ A.home := ⟨q,rfl⟩
  have he : A.angle z = q := A.crossing.upper.sphere_left q
  have hw : A.disk D e z ≠ 0 := by
    intro hw
    have hh := C.near_site hz hq
    rw [hw] at hh
    exact hn (he.symm.trans (congrArg A.angle hh.symm))
  obtain ⟨c,hc,hs,hd,⟨s,ht,hu⟩,_⟩ := C.grow hz hq hw
  have ha : c 0 ∈ A.home := hc.symm ▸ hz
  refine ⟨A.angle ∘ c,by rw [comp_apply,hc,he],(A.angle_smooth ha).comp _ hs,hd,
    s,ht,hu.congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.continuousAt.eventually (A.home_open.eventually_mem ha)] with t h
  exact A.glow_angle D e δ h

end Caps
end Stage
end TwoLink.External.Morse
