module

public import TwoLink.External.MorseMergeAdjacent
public import TwoLink.External.MorseMergePair
public import TwoLink.External.MorseMergeMinimum
public import TwoLink.External.MorseRimTop

/-!
# A cancellable pair at a surplus extremum

For either direction of a Morse height, given a local minimum with
a lower point in the body, find two consecutive stages of indices
zero and one with exactly one incidence. The construction works for
every passage across the intervening regular band.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse.Sort

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {f g : B.X → ℝ} {x y : B.X}
  {V : Set B.X} {a b r : ℝ}

structure Pair (H : B.Height) where
  g : B.X → ℝ
  A : Stage g 0 3
  D : Stage g 1 2
  stages : A.Consecutive D
  once : ∀ {L : EndShift 3 g (g A.x+A.d)} {R : EndShift 3 g (g D.x-D.d)}
    (P : Passage A.B D.A L R), A.Once D P
  kept : ∃ G : B.Height, View G g ∧ G.events = H.events

theorem Ready.pair (T : Ready H f x y) : Nonempty (Pair H) := by
  obtain ⟨G,g,he,T',ha⟩ := T.adjacent
  obtain ⟨N⟩ := T'.view.normal T'.first
  obtain ⟨M⟩ := T'.view.normal T'.last
  have hi := (minimum_iff N).mp T'.minimum
  have hj := T'.one M
  obtain ⟨A,D,hA,hD,hs⟩ := T'.view.pair ha N M hi (show 3-N.index = 3 by omega)
    hj (show 3-M.index = 2 by omega)
  obtain ⟨V,C⟩ := T'.meet
  rw [← hA,← hD] at C
  exact ⟨⟨g,A,D,hs,fun P => C.once A D B.compact T'.view.smooth.continuous P,
    G,T'.view,he⟩⟩

theorem View.pair_of_minimum (h : View H f) (hc : IsPathConnected B.K)
    (hx : x ∈ H.events) (hm : IsLocalMin f x) (hy : y ∈ B.K) (hl : f y < f x) :
    Nonempty (Pair H) := by
  obtain ⟨u,v,T⟩ := h.ready hc ⟨x,hx,hm,y,hy,hl⟩
  exact T.pair

namespace Pair

variable (P : Pair H)

lemma events : P.A.x ∈ H.events ∧ P.D.x ∈ H.events := by
  obtain ⟨G,h,he⟩ := P.kept
  rw [← he]
  refine ⟨⟨h.inside ?_ ?_,h.critical.mp P.stages.left⟩,
    ⟨h.inside ?_ ?_,h.critical.mp P.stages.right⟩⟩
  · exact P.stages.low.le.trans P.stages.first.1
  · exact P.stages.first.2.trans P.stages.high.le
  · exact P.stages.low.le.trans P.stages.last.1
  exact P.stages.last.2.trans P.stages.high.le

theorem delete (h : P.A.Cancel01 P.D) :
    ∃ G : B.Height, G.events = H.events \ {P.A.x,P.D.x} := by
  obtain ⟨L,R,hr⟩ := h
  obtain ⟨Q⟩ := P.stages.passage L R
  obtain ⟨T⟩ := hr Q (P.once Q)
  obtain ⟨F,hF,he⟩ := P.kept
  rw [← he]
  exact hF.remove T P.stages.low P.stages.high P.stages.first P.stages.last P.stages.only

theorem decrease (h : P.A.Cancel01 P.D) :
    ∃ G : B.Height, G.events.ncard < H.events.ncard := by
  obtain ⟨G,he⟩ := P.delete h
  refine ⟨G,ncard_lt_ncard ?_ H.finite⟩
  rw [he]
  exact ⟨sdiff_subset,fun h => (h P.events.1).2 (Or.inl rfl)⟩

end Pair

end TwoLink.External.Morse.Merge
