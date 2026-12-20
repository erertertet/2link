module

public import TwoLink.External.PeakTransport

/-!
# Gluing the two stages along a parametrized regular level
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Peak

variable {B C : FibreBody} {H : B.Height} {c : ℝ}
  {A : Stage H.f 1 2} {D : Stage H.f 2 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace (E 2) S]
  {T U : Curve.Tube S} (L : H.Lower A c) (R : H.Upper D c) (Y : Level 2 H.f c)
  (e : S ≃ₘ⟮𝓡 2,𝓡 2⟯ Y.Space) (hT : T.Smooth) (hU : U.Smooth) (h : T.Transverse U)
  (hf : (T.trace ∩ U.trace).Finite) (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ)
  (hl : Across H.f (H.f A.x+A.d) c A.waist (fun u => Y.incl (e (T.core u))))
  (hr : Across H.f c (H.f D.x-D.d) (fun u => Y.incl (e (U.core u))) D.footCircle)

def join (L : H.Lower A c) (R : H.Upper D c) (Y : Level 2 H.f c)
    (e : S ≃ₘ⟮𝓡 2,𝓡 2⟯ Y.Space) (hT : T.Smooth) (hU : U.Smooth) (h : T.Transverse U)
    (hf : (T.trace ∩ U.trace).Finite) (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ)
    (hl : Across H.f (H.f A.x+A.d) c A.waist (fun u => Y.incl (e (T.core u))))
    (hr : Across H.f c (H.f D.x-D.d) (fun u => Y.incl (e (U.core u))) D.footCircle) :
    H.Peak :=
  ⟨A,D,L.pair R,c,L.gap,R.gap,Y,T.push e,U.push e,
    ⟨hT.push e,hU.push e,h.push e hT hU,hl,hr⟩,
    T.push_finite U e hf,T.push_free e ht,U.push_free e hu⟩

lemma join_count :
    (join L R Y e hT hU h hf ht hu hl hr).count = (T.trace ∩ U.trace).ncard :=
  T.push_count U e

theorem move (p : H.Peak) (G : C.Height) {V : Set ℝ} (E : Band 2 H.f G.f V)
    (hs : Icc (H.f p.A.x-2*p.A.d) (H.f p.D.x+2*p.D.d) ⊆ V) :
    ∃ q : G.Peak, q.count = p.count := by
  have ha : H.f p.A.x-2*p.A.d ≤ p.c := by linarith [p.A.positive,p.lo]
  have hb : p.c ≤ H.f p.D.x+2*p.D.d := by linarith [p.D.positive,p.hi]
  have hc := hs (show p.c ∈ Icc _ _ from ⟨ha,hb⟩)
  obtain ⟨A,hA,h₁⟩ := (p.lower p.lo le_rfl).move G E p.inside.2.le
    ((Icc_subset_Icc le_rfl hb).trans hs) p.meeting.left
  obtain ⟨D,hD,h₂⟩ := (p.upper le_rfl p.hi).move G E
    ((Icc_subset_Icc ha le_rfl).trans hs) p.meeting.right
  let Z := E.level G.smooth hc p.Y
  let e := E.face p.Y Z hc
  exact ⟨join hA hD Z e p.meeting.first p.meeting.second p.meeting.transverse p.finite
    p.freeT p.freeU h₁ h₂,p.T.push_count p.U e⟩

end Peak
end TwoLink.External.FibreBody.Height
