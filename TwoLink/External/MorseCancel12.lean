module

public import TwoLink.External.MorseCancel01
public import TwoLink.External.MorseCancelSaddlePanel
public import TwoLink.External.MorseCancelSpanSeamStart
public import TwoLink.External.MorseCancelSpanSeamEnd

/-!
# Cancellation of transverse consecutive index-one and index-two handles

The end germs are fixed by the stages. An arbitrary intervening passage
is allowed. A single transverse crossing gives joint coordinates on
the regular level and specifies compatible angular cutoffs on both
saddles. All three regular panels then agree on neighborhoods of the
seams, producing a replacement on the same three-manifold.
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

variable [T2Space X] {A : Stage f 1 2} {D : Stage f 2 1}

theorem cancel12 (h : A.Consecutive D)
    {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
    (hL : A.TopShift L) (hR : D.BottomShift R)
    (P : Passage A.B D.A L R)
    (ht : (A.beltCurve.push P.e).Transverse D.attachCurve)
    (hu : ∃! z, z ∈ (A.beltCurve.push P.e).trace ∩ D.attachCurve.trace) :
    Nonempty (Replacement f (f A.x-A.d) (f D.x+D.d)) := by
  obtain ⟨δ,g,C,H⟩ := (A.exitStripe P).joint_exists D.entryStripe ht hu
  obtain ⟨S⟩ := Span.make A.positive D.positive h.gap
  obtain ⟨S'⟩ := Span.make D.positive A.positive
    (show 1-f D.x+D.d < 1-f A.x-A.d by linarith [h.gap])
  obtain ⟨J⟩ := Ramp.exists_ramp A.positive
  obtain ⟨J'⟩ := Ramp.exists_ramp D.positive
  let F : Saddle (f A.x) A.d (f D.x) D.d δ :=
    ⟨S,C.bearing,J,C.radius.positive,C.radius.size,C.radius.small⟩
  let F' : Saddle (1-f D.x) D.d (1-f A.x) A.d δ :=
    ⟨S',H.bearing,J',H.radius.positive,H.radius.size,H.radius.small⟩
  obtain ⟨K,hK,h₀⟩ := saddle_start A D F h.lower_only
  obtain ⟨M,hM⟩ := pair_panel P S S' C
  obtain ⟨N,hN,h₁⟩ := saddle_end A D F' h.upper_only
  refine M.replace P K N S.ua S.bv ?_ ?_ h₀ h₁
  · rw [hK,hM]
    exact pair_start P S S' hL C J
  rw [hN,hM]
  exact pair_end P S S' hR H J'

theorem Consecutive.cancel12 [SecondCountableTopology X] (h : A.Consecutive D) :
    A.Cancel12 D := by
  obtain ⟨L,R,hL,hR⟩ := h.shifts
  exact ⟨L,R,fun P => Stage.cancel12 h hL hR P⟩

end Stage
end TwoLink.External.Morse
