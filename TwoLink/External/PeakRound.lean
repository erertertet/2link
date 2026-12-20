module

public import TwoLink.External.PeakExterior
public import TwoLink.External.PeakCancel
public import TwoLink.External.RoundSides

/-!
# Decrease of the intersection rank for the level framing

The new two-handle pairs with the old one-handle. The new one-handle
pairs with the old two-handle and admits cancellation at a single
crossing. The lower pair is disjoint from the entire replacement.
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

theorem round_peaks :
    ∃ q s : r.V.roundHeight.Peak,
      rank q.count < rank p.count ∧ s.count = 1 ∧
      r.V.roundHeight.f q.D.x+2*q.D.d < r.V.roundHeight.f s.A.x-s.A.d := by
  have hs (t : ℝ) (ht : 2*r.V.W.δ ≤ |t-p.c|) : t ∈ {v | r.V.W.δ/2 < |v-p.c|} := by
    change r.V.W.δ/2 < |t-p.c|
    linarith [r.V.W.pos]
  obtain ⟨A,L,e,hA,h₁,he⟩ := r.below r.V.roundHeight r.V.roundBand hs
  obtain ⟨D,R,j,hD,h₂,hj⟩ := r.above r.V.roundHeight r.V.roundBand hs
  obtain ⟨D',hD',hd,h₃⟩ := r.V.round_lower
  obtain ⟨A',hA',ha,h₄⟩ := r.V.round_upper
  have h₃' : Across r.V.roundHeight.f (p.c-2*r.V.W.δ) (r.V.roundHeight.f D'.x-D'.d)
      (fun u => L.incl (e (r.V.Z.core u))) D'.footCircle := by
    simp only [he]
    exact h₃
  have h₄' : Across r.V.roundHeight.f (r.V.roundHeight.f A'.x+A'.d) (p.c+2*r.V.W.δ)
      A'.waist (fun u => R.incl (j (r.V.Z.core u))) := by
    simp only [hj]
    exact h₄
  have ht := p.meeting.first
  have hu := p.meeting.second
  have hz := r.V.smooth
  have hu' := r.transverse.symm hu hz
  let q := join hA hD' L e ht hz r.round (r.round.finite ht hz) p.freeT r.free h₁ h₃'
  let s := join hA' hD R j hz hu hu' (hu'.finite hz hu) r.free p.freeU h₄' h₂
  refine ⟨q,s,?_,?_,hd.trans ha⟩
  · have heq : q.count = (p.T.trace ∩ r.V.Z.trace).ncard := p.T.push_count _ e
    rw [heq]
    exact r.round_lt
  have heq : s.count = (r.V.Z.trace ∩ p.U.trace).ncard := r.V.Z.push_count _ j
  rw [heq,inter_comm]
  exact r.one

theorem round_peak (h : ∀ q : r.V.roundHeight.Peak, q.A.Cancel12 q.D) :
    ∃ (G : r.V.site.result.Height) (q : G.Peak),
      G.events.ncard ≤ H.events.ncard ∧ rank q.count < rank p.count := by
  obtain ⟨q,s,hq,hs,he⟩ := r.round_peaks
  obtain ⟨G,t,hg,ht⟩ := s.erase_above q he (h s) hs
  exact ⟨G,t,Nat.le_of_add_le_add_right (hg.trans_le r.V.round_count_le),
    (congrArg rank ht).trans_lt hq⟩

end Peak.Reduction
end TwoLink.External.FibreBody.Height
