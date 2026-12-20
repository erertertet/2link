module

public import TwoLink.External.PeakExterior
public import TwoLink.External.TwistedAdjust

/-!
# Decrease of the intersection rank for the twisted framing

Use the regular level at the lower edge as the new reference surface.
The downward passage carries the original attaching circle through
the prescribed twist. All original critical points persist.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Peak.Reduction

variable {B : FibreBody} {H : B.Height} {p : H.Peak} (r : p.Reduction)

theorem twisted_peak :
    ∃ q : r.V.twistedHeight.Peak, rank q.count < rank p.count := by
  have hs (t : ℝ) (ht : 2*r.V.W.δ ≤ |t-p.c|) : t ∈ {v | v ≠ p.c} := by
    change t ≠ p.c
    rintro rfl
    rw [sub_self,abs_zero] at ht
    linarith [r.V.W.pos]
  obtain ⟨A,L,e,hA,h₁,he⟩ := r.below r.V.twistedHeight r.V.twistedBand hs
  obtain ⟨D,R,j,hD,h₂,hj⟩ := r.above r.V.twistedHeight r.V.twistedBand hs
  have hD' := hD.extend (by linarith [r.V.W.pos] :
    p.c-2*r.V.W.δ ≤ p.c+2*r.V.W.δ) r.V.twisted_middle_clear
  obtain ⟨P⟩ := r.V.twistedHeight.end_shift (by linarith [r.V.W.hi,r.V.W.pos]) R
  have ha : Across r.V.twistedHeight.f (p.c-2*r.V.W.δ) (p.c+2*r.V.W.δ)
      (fun u => L.incl (e ((p.U.push r.E).core u))) (fun u => R.incl (j (p.U.core u))) := by
    simp only [he,hj,Curve.Tube.push_core]
    exact r.V.twist_across r.sign r.twist p.U
  have ht := p.meeting.first
  have hu := p.meeting.second.push r.E
  let hm := join hA hD' L e ht hu r.turned (r.turned.finite ht hu) p.freeT
    (p.U.push_free r.E p.freeU) h₁ (ha.trans h₂ R P)
  refine ⟨hm,?_⟩
  have heq : hm.count = (p.T.trace ∩ (p.U.push r.E).trace).ncard :=
    p.T.push_count _ e
  rw [heq]
  exact r.turned_lt

end Peak.Reduction
end TwoLink.External.FibreBody.Height
