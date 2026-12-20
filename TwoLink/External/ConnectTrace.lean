module

public import TwoLink.External.ConnectStep

/-!
# Connected regular meridian traces

Minimize the total number of components while retaining the
boundary product tube and the surjective boundary marking. Any
disconnected level would admit a marked joining arc and a regular
one-handle insertion decreasing this number.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

variable {m : ℕ} {L : TwoLink m} {M : Trace L}

theorem Trace.Marked.connect (h : M.Marked) :
    ∃ N : Trace L, N.Marked ∧ N.T = M.T ∧ ∀ i, PathConnectedSpace (N.part i) := by
  classical
  let P (n : ℕ) := ∃ N : Trace L, N.Marked ∧ N.T = M.T ∧ N.count = n
  have hp : ∃ n, P n := ⟨M.count,M,h,rfl,rfl⟩
  obtain ⟨N,hn,ht,he⟩ := Nat.find_spec hp
  refine ⟨N,hn,ht,fun i => ?_⟩
  by_contra hi
  obtain ⟨Q,hq,ht',hd⟩ := Trace.step hn hi
  exact Nat.find_min hp (hd.trans_eq he) ⟨Q,hq,ht'.trans ht,rfl⟩

/-- Preserve the specified smooth product tube. -/
theorem connected_trace_of_smooth (hm : 2 ≤ m) {T : ProductTube L} (h : Smooth T) :
    ∃ M : Trace L, M.Marked ∧ M.T = T ∧ ∀ i, PathConnectedSpace (M.part i) := by
  obtain ⟨M,hM,he⟩ := marked_trace_of_smooth hm h
  obtain ⟨N,hN,ht,hc⟩ := hM.connect
  exact ⟨N,hN,ht.trans he,hc⟩

/-- All compact three-levels can be taken path connected. -/
theorem connected_trace (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ M : Trace L, ∀ i, PathConnectedSpace (M.part i) := by
  obtain ⟨M,hM⟩ := marked_trace hm L
  obtain ⟨N,_,_,hc⟩ := hM.connect
  exact ⟨N,hc⟩

end TwoLink.External.Meridian
