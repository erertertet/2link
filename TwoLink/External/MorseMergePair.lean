module

public import TwoLink.External.MorseMergeView

/-!
# Isolating two consecutive Morse stages

Choose the chart radii small enough to leave a nonempty regular
interval, while keeping both closed stages strictly between the
boundary heights. Neither the construction nor passage across the
gap requires any restriction on the two indices.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold

section Stages

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
    {f : X → ℝ} {x : X} {k l m n : ℕ}

namespace Stage

structure Consecutive (A : Stage f k l) (D : Stage f m n) : Prop where
  left : Critical 3 f A.x
  right : Critical 3 f D.x
  low : 0 < f A.x-A.d
  high : f D.x+D.d < 1
  gap : f A.x+A.d < f D.x-D.d
  compact : IsCompact (f ⁻¹' Icc (f A.x-A.d) (f D.x+D.d))
  only : ∀ z, f z ∈ Icc (f A.x-A.d) (f D.x+D.d) → Critical 3 f z → z = A.x ∨ z = D.x

namespace Consecutive

variable {A : Stage f k l} {D : Stage f m n} (h : A.Consecutive D)
include h

lemma first : f A.x ∈ Icc (f A.x-A.d) (f D.x+D.d) := by
  constructor <;> linarith [A.positive,D.positive,h.gap]

lemma last : f D.x ∈ Icc (f A.x-A.d) (f D.x+D.d) := by
  constructor <;> linarith [A.positive,D.positive,h.gap]

omit h in
lemma sub (A : Stage f k l) (D : Stage f m n) : Icc (f A.x+A.d) (f D.x-D.d) ⊆ Icc (f A.x-A.d) (f D.x+D.d) :=
  Icc_subset_Icc (by linarith [A.positive]) (by linarith [D.positive])

lemma regular (z : X) (hz : f z ∈ Icc (f A.x+A.d) (f D.x-D.d)) : ¬ Critical 3 f z := by
  intro hc
  rcases h.only _ (sub A D hz) hc with rfl | rfl
  · linarith [hz.1,A.positive]
  linarith [hz.2,D.positive]

lemma middle : IsCompact (f ⁻¹' Icc (f A.x+A.d) (f D.x-D.d)) :=
  h.compact.of_isClosed_subset (isClosed_Icc.preimage A.A.smooth.continuous)
    (preimage_mono (sub A D))

theorem passage [IsManifold (𝓡 3) ∞ X] [T2Space X] [SecondCountableTopology X]
    (L : EndShift 3 f (f A.x+A.d)) (R : EndShift 3 f (f D.x-D.d)) :
    Nonempty (Passage A.B D.A L R) :=
  Passage.exists_passage _ _ _ _ h.gap h.middle h.regular

end Consecutive
end Stage

theorem Normal.small_stage [IsManifold (𝓡 3) ∞ X] [T2Space X] [SecondCountableTopology X]
    (N : Normal 3 f x) (hi : N.index = k) (hj : 3-N.index = l)
    (hf : Smooth 3 f) {r : ℝ} (hr : 0 < r)
    (hk : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ z, f z ∈ Icc (f x-r) (f x+r) → Critical 3 f z → z = x) :
    ∃ A : Stage f k l, A.x = x ∧ A.d < r := by
  obtain ⟨d,hd,⟨P⟩⟩ := N.small_product hf hr hk hu
  have hs : Icc (f x-d) (f x+d) ⊆ Icc (f x-r) (f x+r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h (z : X) (hz : f z ∈ Icc (f x-d) (f x+d)) := hu z (hs hz)
  exact ⟨⟨x,N,hi,hj,d,lowerLevel hf P.fits.1 h,upperLevel hf P.fits.1 h,P⟩,rfl,hd⟩

end Stages

namespace Merge

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

theorem View.pair {B : FibreBody} {H : B.Height} {f : B.X → ℝ} {x y : B.X}
    {k l m n : ℕ} (h : View H f) (ha : Sort.Adjacent H.events f x y)
    (N : Normal 3 f x) (M : Normal 3 f y)
    (h₁ : N.index = k) (h₂ : 3-N.index = l) (h₃ : M.index = m) (h₄ : 3-M.index = n) :
    ∃ (A : Stage f k l) (D : Stage f m n), A.x = x ∧ D.x = y ∧ A.Consecutive D := by
  obtain ⟨p,hp,hl,hu,he⟩ := h.isolate ha
  have hxy := ha.2.2.1
  let r := min p ((f y-f x)/3)
  have hr : 0 < r := lt_min hp (by linarith)
  have hp' : r ≤ p := min_le_left _ _
  have hg : f x+r < f y-r := by linarith [show r ≤ (f y-f x)/3 from min_le_right _ _]
  have hi (z : B.X) (hz : f z ∈ Icc (f x-r) (f x+r)) (hc : Critical 3 f z) : z = x := by
    refine (he z ⟨by linarith [hz.1],by linarith [hz.2]⟩ hc).resolve_right ?_
    rintro rfl
    linarith [hz.2]
  have hj (z : B.X) (hz : f z ∈ Icc (f y-r) (f y+r)) (hc : Critical 3 f z) : z = y := by
    refine (he z ⟨by linarith [hz.1],by linarith [hz.2]⟩ hc).resolve_left ?_
    rintro rfl
    linarith [hz.1]
  obtain ⟨A,hA,hd⟩ := N.small_stage h₁ h₂ h.smooth hr
    (h.band (by linarith) (by linarith)) hi
  obtain ⟨D,hD,he'⟩ := M.small_stage h₃ h₄ h.smooth hr
    (h.band (by linarith) (by linarith)) hj
  refine ⟨A,D,hA,hD,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hA]; exact h.critical.mpr ha.1.2
  · rw [hD]; exact h.critical.mpr ha.2.1.2
  · rw [hA]; linarith
  · rw [hD]; linarith
  · rw [hA,hD];linarith
  · rw [hA,hD]; exact h.band (by linarith) (by linarith)
  rw [hA,hD]
  exact fun z hz => he z ⟨by linarith [hz.1],by linarith [hz.2]⟩

end Merge

end TwoLink.External.Morse
