module

public import TwoLink.External.MorseCancelMiddleSlope
public import TwoLink.External.MorseCancelLowSeam
public import TwoLink.External.MorseCancelHighSeam
public import TwoLink.External.MorseMergePair

/-!
# Cancellation of a minimum against an incident index-one handle

A passage may be chosen arbitrarily between fixed end germs. Exactly one
attaching point must return to the sphere born at the minimum. Reflection
then gives the dual statement for a maximum.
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

variable [T2Space X]

namespace Consecutive

variable {k l m n : ℕ} {A : Stage f k l} {D : Stage f m n} (h : A.Consecutive D)
include h

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
lemma lower_only (y : X) (hy : f y ∈ Icc (f A.x-A.d) (f A.x+A.d)) (hc : Critical 3 f y) :
    y = A.x := by
  have hv : f y < f D.x := by linarith [hy.2,h.gap,D.positive]
  exact (h.only y ⟨hy.1,by linarith [D.positive]⟩ hc).resolve_right
    (fun he => hv.ne (congrArg f he))

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
lemma upper_only (y : X) (hy : f y ∈ Icc (f D.x-D.d) (f D.x+D.d)) (hc : Critical 3 f y) :
    y = D.x := by
  have hv : f A.x < f y := by linarith [hy.1,h.gap,A.positive]
  exact (h.only y ⟨by linarith [A.positive],hy.2⟩ hc).resolve_left
    (fun he => hv.ne' (congrArg f he))

lemma shifts [SecondCountableTopology X] :
    ∃ (L : EndShift 3 f (f A.x+A.d)) (R : EndShift 3 f (f D.x-D.d)),
      A.TopShift L ∧ D.BottomShift R := by
  obtain ⟨L,hL⟩ := A.top_shift (h.middle.of_isClosed_subset
    (isClosed_singleton.preimage A.A.smooth.continuous)
    (preimage_mono (singleton_subset_iff.mpr (left_mem_Icc.mpr h.gap.le))))
  obtain ⟨R,hR⟩ := D.bottom_shift (h.middle.of_isClosed_subset
    (isClosed_singleton.preimage A.A.smooth.continuous)
    (preimage_mono (singleton_subset_iff.mpr (right_mem_Icc.mpr h.gap.le))))
  exact ⟨L,R,hL,hR⟩

end Consecutive

variable {A : Stage f 0 3} {D : Stage f 1 2}

theorem cancel01 (h : A.Consecutive D)
    {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
    (hL : A.TopShift L) (hR : D.BottomShift R)
    (P : Passage A.B D.A L R) (ho : A.Once D P) :
    Nonempty (Replacement f (f A.x-A.d) (f D.x+D.d)) := by
  obtain ⟨p,δ,C⟩ := A.caps_of_once D P ho
  obtain ⟨W⟩ := Window.make (show f A.x-A.d < f A.x+A.d by linarith [A.positive])
    h.gap (show f D.x-D.d < f D.x+D.d by linarith [D.positive])
  obtain ⟨J⟩ := Ramp.exists_ramp (lt_add_of_pos_right (f A.x) A.positive)
  obtain ⟨K,hK,h₀⟩ := A.low_panel W J C.angular h.lower_only
  obtain ⟨M,hM⟩ := C.middle_panel W
  obtain ⟨N,hN,h₁⟩ := D.high_panel W p C.pos C.small h.upper_only
  refine M.replace P K N W.ua W.bv ?_ ?_ h₀ h₁
  · rw [hK,hM]
    exact low_seam P W J p δ hL
  rw [hN,hM]
  exact high_seam P W C hR

theorem Consecutive.cancel01 [SecondCountableTopology X] (h : A.Consecutive D) :
    A.Cancel01 D := by
  obtain ⟨L,R,hL,hR⟩ := h.shifts
  exact ⟨L,R,fun P => Stage.cancel01 h hL hR P⟩

end Stage
end TwoLink.External.Morse
