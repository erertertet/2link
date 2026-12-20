module

public import TwoLink.External.PeakStart
public import TwoLink.External.PeakRound
public import TwoLink.External.PeakTwisted
public import TwoLink.External.FibreObstruction
public import TwoLink.External.SiteConnected

/-!
# Descent on critical points and intersections

Minimize the number of critical points over all connected obstructed
bodies. With that number fixed, minimize the intersection rank of a
marked pair. A single crossing contradicts the first minimum. For all
other counts both possible framings contradict the second minimum.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

open Peak

structure Obstruction where
  B : FibreBody
  blocked : B.Blocked
  connected : PathConnectedSpace B.K
  H : B.Height
  p : H.Peak

namespace Obstruction

theorem exists_of_blocked {B : FibreBody} (h : B.Blocked) (hc : PathConnectedSpace B.K)
    (H : B.Height) : ∃ W : Obstruction, W.H.events.ncard ≤ H.events.ncard := by
  obtain ⟨G,hg,⟨p⟩⟩ := H.minimal_peak h.collar.some
    (isPathConnected_iff_pathConnectedSpace.mpr hc) h.nontrivial
  exact ⟨⟨B,h,hc,G,p⟩,hg H⟩

def Least (W : Obstruction) : Prop :=
  (∀ V : Obstruction, W.H.events.ncard ≤ V.H.events.ncard) ∧
    ∀ V : Obstruction, V.H.events.ncard ≤ W.H.events.ncard →
      rank W.p.count ≤ rank V.p.count

theorem least (W : Obstruction) : ∃ V : Obstruction, V.Least := by
  classical
  let P (n : ℕ) := ∃ V : Obstruction, V.H.events.ncard = n
  have hp : ∃ n, P n := ⟨_,W,rfl⟩
  obtain ⟨V,hv⟩ := Nat.find_spec hp
  let Q (k : ℕ) := ∃ U : Obstruction, U.H.events.ncard ≤ Nat.find hp ∧ rank U.p.count = k
  have hq : ∃ k, Q k := ⟨_,V,hv.le,rfl⟩
  obtain ⟨U,hu,hk⟩ := Nat.find_spec hq
  exact ⟨U,fun X => hu.trans (Nat.find_min' hp ⟨X,rfl⟩),
    fun X hx => hk.trans_le (Nat.find_min' hq ⟨X,hx.trans hu,rfl⟩)⟩

variable {W : Obstruction} (hw : W.Least)

include hw in
theorem Least.not_one (hc : W.p.A.Cancel12 W.p.D) : W.p.count ≠ 1 := by
  intro he
  obtain ⟨G,hg,_⟩ := W.p.erase hc he
  obtain ⟨V,hv⟩ := exists_of_blocked W.blocked W.connected G
  have hn := (hw.1 V).trans hv
  omega

include hw in
theorem Least.impossible
    (hc : ∀ {B : FibreBody} {H : B.Height} (p : H.Peak), p.A.Cancel12 p.D) : False := by
  obtain ⟨O⟩ := W.blocked.orient W.H W.p.inside.2 W.p.Y
  obtain ⟨r⟩ := W.p.reduce O (hw.not_one (hc W.p))
  rcases W.blocked.step r.V.site with h|h
  · obtain ⟨G,q,hg,hq⟩ := r.round_peak hc
    exact hq.not_ge (hw.2 ⟨_,h,r.V.site.connected W.connected,G,q⟩ hg)
  obtain ⟨q,hq⟩ := r.twisted_peak
  exact hq.not_ge (hw.2 ⟨_,h,r.V.site.twisted.connected W.connected,r.V.twistedHeight,q⟩
    r.V.twisted_count.le)

end Obstruction

theorem resolve {B : FibreBody}
    (hc : ∀ {C : FibreBody} {G : C.Height} (p : G.Peak), p.A.Cancel12 p.D)
    (h : B.Blocked) (hk : PathConnectedSpace B.K) : False := by
  obtain ⟨W,_⟩ := Obstruction.exists_of_blocked h hk h.height.some
  obtain ⟨V,hv⟩ := W.least
  exact hv.impossible hc

end TwoLink.External.FibreBody.Height
