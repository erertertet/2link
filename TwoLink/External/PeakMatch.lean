module

public import TwoLink.External.BandCircle
public import TwoLink.External.MorseAcross
public import TwoLink.External.MorseCancelPair
public import TwoLink.External.MorsePeakTrace
public import TwoLink.External.CurveTransverse

/-!
# Reading a single crossing on an intermediate level

The two tubes may have arbitrary transverse parametrizations.
Only their core curves must follow the marked circles of the stages.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External

open Set Function Filter Manifold Morse
open scoped Topology Manifold ContDiff

namespace Curve.Tube

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (E 2) S]
  [TopologicalSpace T] [ChartedSpace (E 2) T]
  (A B : Tube S) (e : S ≃ₘ⟮𝓡 2,𝓡 2⟯ T)

lemma push_inter : (A.push e).trace ∩ (B.push e).trace = e '' (A.trace ∩ B.trace) := by
  rw [push_trace,push_trace]
  exact (image_inter e.injective).symm

lemma push_count : ((A.push e).trace ∩ (B.push e).trace).ncard =
    (A.trace ∩ B.trace).ncard := by
  rw [push_inter]
  exact e.injective.injOn.ncard_image

lemma push_free (h : IsPreconnected A.traceᶜ) : IsPreconnected (A.push e).traceᶜ := by
  have he : (A.push e).traceᶜ = e '' A.traceᶜ := by
    ext y
    obtain ⟨x,hx⟩ := e.surjective y
    change e x = y at hx
    subst y
    rw [mem_compl_iff,mem_push_trace]
    change x ∈ A.traceᶜ ↔ _
    exact ((show Injective (fun x => e x) from e.injective).mem_set_image).symm
  rw [he]
  exact h.image _ e.continuous.continuousOn

lemma push_finite (h : (A.trace ∩ B.trace).Finite) :
    ((A.push e).trace ∩ (B.push e).trace).Finite := by
  rw [push_inter]; exact h.image _

end Curve.Tube

namespace Morse

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X]
  {f : X → ℝ} {c : ℝ} (A : Stage f 1 2) (D : Stage f 2 1)
  (Y : Level 2 f c) (T U : Curve.Tube Y.Space)

structure Meeting : Prop where
  first : T.Smooth
  second : U.Smooth
  transverse : T.Transverse U
  left : Across f (f A.x+A.d) c A.waist (Y.incl ∘ T.core)
  right : Across f c (f D.x-D.d) (Y.incl ∘ U.core) D.footCircle

namespace Meeting

variable {A D Y T U} (m : Meeting A D Y T U)
  {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
  {P : EndShift 3 f c}

lemma waist_map (Q : Passage A.B Y L P)
    (h : ∀ u, ∃ v, A.B.incl v = A.waist u ∧ Y.incl (Q.e v) = (Y.incl ∘ T.core) u)
    (u : Sphere 1) : Q.e (A.beltCurve.core u) = T.core u := by
  obtain ⟨v,hv,he⟩ := h u
  have hv' : v = A.beltCurve.core u := A.B.injective hv
  exact hv' ▸ Y.injective he

lemma foot_map (Q : Passage Y D.A P R)
    (h : ∀ u, ∃ v, Y.incl v = (Y.incl ∘ U.core) u ∧ D.A.incl (Q.e v) = D.footCircle u)
    (u : Sphere 1) : Q.e (U.core u) = D.attachCurve.core u := by
  obtain ⟨v,hv,he⟩ := h u
  have hv' : v = U.core u := Y.injective hv
  exact hv' ▸ D.A.injective he

include m in
theorem cancel (h : A.Cancel12 D) (P : EndShift 3 f c)
    (hc : (T.trace ∩ U.trace).ncard = 1) :
    Nonempty (Replacement f (f A.x-A.d) (f D.x+D.d)) := by
  obtain ⟨L,R,h⟩ := h
  obtain ⟨Q,hq⟩ := m.left A.B Y L P
  obtain ⟨S,hs⟩ := m.right Y D.A P R
  have ht : (A.beltCurve.push (Q.trans S).e).trace = (T.push S.e).trace := by
    apply congrArg Set.range
    funext u
    rw [Curve.Tube.push_core,Curve.Tube.push_core,Passage.trans_e,waist_map Q hq]
  have hu : D.attachCurve.trace = (U.push S.e).trace := by
    apply congrArg Set.range
    funext u
    rw [Curve.Tube.push_core,foot_map S hs]
  refine h (Q.trans S) ?_ ?_
  · exact (m.transverse.push S.e m.first m.second).congr (m.first.push S.e)
      (m.second.push S.e) (A.beltCurve_smooth.push _) D.attachCurve_smooth ht hu
  rw [ht,hu]
  obtain ⟨y,hy⟩ := ncard_eq_one.mp ((T.push_count U S.e).trans hc)
  rw [hy]
  exact ⟨y,mem_singleton y,fun _ h => h⟩

end Meeting
end Morse
end TwoLink.External
