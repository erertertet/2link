module

public import TwoLink.External.ConnectTrace
public import TwoLink.External.ParamSlice
public import TwoLink.External.MorseBall
public import TwoLink.External.LevelSurface
public import TwoLink.External.MorseRim

/-!
# Reduction of the slicing problem to a single connected three-manifold

A counterexample supplies a connected compact fibre that cannot be
resolved inside its marked family. At each circle at least one of the
two consecutive framings would have to preserve this obstruction.
The formulation forgets the ambient family when comparing complexity.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External

open Set Morse
open scoped Topology ContDiff Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Meridian.Trace

theorem connected_family {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ (M : Trace L) (F : M.Family), F.AllConnected := by
  obtain ⟨M,hc⟩ := connected_trace hm L
  obtain ⟨D⟩ := M.hole
  exact ⟨M,D.family,hc⟩

end Meridian.Trace

namespace FibreBody

def Blocked (B : FibreBody) : Prop :=
  ∃ (m : ℕ) (L : TwoLink m) (M : Meridian.Trace L) (F : M.Family) (i : Fin m),
    F.B i = B ∧ ¬F.Resolves i

namespace Blocked

variable {B : FibreBody} (h : B.Blocked)

include h

theorem collar : Nonempty B.Collar := by
  obtain ⟨_,_,_,F,i,rfl,_⟩ := h
  exact (F.A i).collar

theorem height : Nonempty B.Height := h.collar.some.height

theorem orient (H : B.Height) {c : ℝ} (hc : c < 1) (Y : Level 2 H.f c) :
    Nonempty (Curve.Orientation Y.Space) := by
  obtain ⟨_,_,_,F,i,rfl,_⟩ := h
  exact (F.A i).level_orientation F.regular H hc Y

theorem nontrivial (H : B.Height) : (points 3 H.f B.K).Nontrivial := by
  rw [← not_subsingleton_iff]
  intro hu
  have hb := H.single_ball h.collar.some hu
  obtain ⟨_,_,_,F,i,rfl,hn⟩ := h
  exact hn (F.resolved i hb)

theorem step (P : B.Site) : P.result.Blocked ∨ P.twisted.result.Blocked := by
  obtain ⟨m,L,M,F,i,rfl,hn⟩ := h
  obtain ⟨G,he,ha⟩ := F.surgery i P
  have hg : ¬G.Resolves i := fun hr => hn (F.resolve_back i ha hr)
  exact he.imp (fun h₀ => ⟨m,L,M,G,i,h₀,hg⟩) (fun h₁ => ⟨m,L,M,G,i,h₁,hg⟩)

end Blocked

theorem blocked_of_not_slice {m : ℕ} (hm : 2 ≤ m) {L : TwoLink m} (hn : ¬SmoothlySlice L) :
    ∃ B : FibreBody, B.Blocked ∧ PathConnectedSpace B.K := by
  obtain ⟨M,F,hc⟩ := Meridian.Trace.connected_family hm L
  by_contra h
  refine hn (F.slice hc (fun G i hi => ?_) hm)
  by_contra hr
  exact h ⟨G.B i,⟨m,L,M,G,i,rfl,hr⟩,hi⟩

end FibreBody

end TwoLink.External
