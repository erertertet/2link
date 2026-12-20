module

public import TwoLink.External.PeakJoin
public import TwoLink.External.BandInverse

/-!
# Effect of a single crossing on other pairs and on the event count

The replacement is confined to the closed interval of the two stages.
An earlier marked pair, including all of both charts, can be retained.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Peak

variable {B : FibreBody} {H : B.Height} (p : H.Peak)

lemma events : {p.A.x,p.D.x} ⊆ H.events := by
  have ha : p.A.x ∈ H.events :=
    ⟨(H.mem _).mpr (p.pair.first.2.trans p.pair.high.le),p.pair.left⟩
  have hb : p.D.x ∈ H.events :=
    ⟨(H.mem _).mpr (p.pair.last.2.trans p.pair.high.le),p.pair.right⟩
  exact insert_subset ha (singleton_subset_iff.mpr hb)

lemma distinct : p.A.x ≠ p.D.x := by
  intro he
  have h := congrArg H.f he
  linarith [p.lo,p.hi,p.A.positive,p.D.positive]

theorem erase (h : p.A.Cancel12 p.D) (hc : p.count = 1) :
    ∃ G : B.Height, G.events.ncard + 2 = H.events.ncard ∧
      Nonempty (Band 2 H.f G.f (Icc (H.f p.A.x-p.A.d) (H.f p.D.x+p.D.d))ᶜ) := by
  obtain ⟨P⟩ := H.end_shift p.inside.2.le p.Y
  obtain ⟨R⟩ := p.meeting.cancel h P hc
  obtain ⟨G,he,hg,_⟩ := H.remove_pair_eq R p.pair.low p.pair.high p.pair.first p.pair.last
    p.pair.only
  refine ⟨G,?_,?_⟩
  · unfold FibreBody.Height.events
    have hk := ncard_le_ncard p.events H.finite
    rw [hg,ncard_sdiff p.events,ncard_pair p.distinct]
    rw [ncard_pair p.distinct] at hk
    exact Nat.sub_add_cancel hk
  obtain ⟨E,_⟩ := Band.identity (n := 2) (g' := G.f) H.smooth.continuous
    (isClosed_Icc (a := H.f p.A.x-p.A.d) (b := H.f p.D.x+p.D.d)).isOpen_compl
    (fun z hz => by rw [he];exact R.outside z hz)
    (fun z hz hm => hz (by rw [he];exact R.inside z hm))
  exact ⟨E⟩

theorem erase_above (q : H.Peak)
    (hs : H.f q.D.x+2*q.D.d < H.f p.A.x-p.A.d)
    (h : p.A.Cancel12 p.D) (hc : p.count = 1) :
    ∃ (G : B.Height) (r : G.Peak), G.events.ncard+2 = H.events.ncard ∧ r.count = q.count := by
  obtain ⟨G,hg,⟨E⟩⟩ := p.erase h hc
  obtain ⟨r,hr⟩ := q.move G E (fun _ ht hm => (ht.2.trans_lt hs).not_ge hm.1)
  exact ⟨G,r,hg,hr⟩

end Peak
end TwoLink.External.FibreBody.Height
