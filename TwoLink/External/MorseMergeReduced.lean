module

public import TwoLink.External.MorseMergeCancel
public import TwoLink.External.MorseBallCenter

/-!
# The extreme indices of a minimal Morse height

A surplus minimum produces a consecutive zero-one pair. Reflecting
the height gives such a pair at every remaining maximum, using the
boundary as the lower set. Local cancellation therefore forces a
unique minimum and no maxima at minimal critical-point count.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Morse.Merge

/-- The local cancellation statement needed on this body. -/
def Cancellation (B : FibreBody) : Prop :=
  ∀ {f : B.X → ℝ} (A : Stage f 0 3) (D : Stage f 1 2),
    A.Consecutive D → A.Cancel01 D

end Morse.Merge

namespace FibreBody.Height

variable {B : FibreBody} {H : B.Height} {ι : B.X → ℕ}

structure Reduced (H : B.Height) (ι : B.X → ℕ) : Prop where
  indices : H.Label ι
  bottom : ∃! x, x ∈ H.events ∧ ι x = 0
  upper : ∀ z ∈ H.events, ι z ≤ 2

def Minimal (H : B.Height) : Prop := ∀ G : B.Height, H.events.ncard ≤ G.events.ncard

lemma Minimal.no_pair (hn : H.Minimal) (hc : Merge.Cancellation B) : ¬Nonempty (Merge.Pair H) := by
  rintro ⟨P⟩
  obtain ⟨G,hg⟩ := P.decrease (hc _ _ P.stages)
  exact hg.not_ge (hn G)

theorem Label.reduced_or_pair (hi : H.Label ι) (hk : IsPathConnected B.K) :
    H.Reduced ι ∨ Nonempty (Merge.Pair H) := by
  by_cases h : Nonempty (Merge.Pair H)
  · exact Or.inr h
  obtain ⟨x,hx,hmin⟩ := H.exists_minimum
  obtain ⟨N,hN⟩ := hi x hx
  have hi₀ : ι x = 0 := hN.symm.trans (index_zero N hmin)
  left
  refine ⟨hi,⟨x,⟨hx,hi₀⟩,?_⟩,?_⟩
  · rintro z ⟨hz,hi'⟩
    obtain ⟨M,hM⟩ := hi z hz
    by_contra hn
    have hl := (hmin z).lt_of_ne (fun he => hn (H.distinct hz hx he.symm))
    exact h (Merge.View.pair_of_minimum (H := H) (f := H.f) (Or.inl rfl)
      hk hz ((Merge.minimum_iff M).mpr (hM.trans hi')) hx.1 hl)
  intro z hz
  obtain ⟨M,hM⟩ := hi z hz
  by_contra! hn
  obtain ⟨P,hP⟩ := M.reflected
  have h₀ : P.index = 0 := by omega
  let w := SurgerySpace.pole 2
  have hr : reflect H.f (B.c (w,0)) < reflect H.f z := by
    rw [reflect,reflect,(H.boundary _).mp (B.rim_frontier w),sub_self]
    exact sub_pos.mpr (event_lt hz)
  exact h (Merge.View.pair_of_minimum (H := H) (f := reflect H.f) (Or.inr rfl)
    hk hz ((Merge.minimum_iff P).mpr h₀) (B.rim_mem w) hr)

theorem Minimal.reduced (hn : H.Minimal) (hi : H.Label ι) (hk : IsPathConnected B.K)
    (hc : Merge.Cancellation B) : H.Reduced ι :=
  (hi.reduced_or_pair hk).resolve_right (hn.no_pair hc)

theorem Minimal.congr (hn : H.Minimal) {G : B.Height} (he : G.events = H.events) :
    G.Minimal := by
  unfold Minimal
  rw [he]
  exact hn

theorem exists_minimal (H : B.Height) : ∃ G : B.Height, G.Minimal := by
  classical
  let P (n : ℕ) := ∃ G : B.Height, G.events.ncard = n
  have h : ∃ n, P n := ⟨_,H,rfl⟩
  obtain ⟨G,hg⟩ := Nat.find_spec h
  exact ⟨G,fun F => hg.trans_le (Nat.find_min' h ⟨F,rfl⟩)⟩

theorem minimal_ordered (H : B.Height) (hk : IsPathConnected B.K)
    (hc : Merge.Cancellation B) :
    ∃ (G : B.Height) (ι : B.X → ℕ), G.Minimal ∧ G.Reduced ι ∧ G.Sorted ι := by
  obtain ⟨G,hg⟩ := H.exists_minimal
  obtain ⟨F,ι,he,hf,hs⟩ := G.ordered
  exact ⟨F,ι,hg.congr he,(hg.congr he).reduced hf hk hc,hs⟩

end FibreBody.Height

end TwoLink.External
