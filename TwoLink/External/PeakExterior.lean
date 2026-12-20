module

public import TwoLink.External.PeakReduction
public import TwoLink.External.PeakJoin
public import TwoLink.External.LevelTrack

/-!
# Transport outside the central window

Only the two outer closed ranges of heights need to be identified.
The regular levels at their ends inherit the same parametrizing surface.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B C : FibreBody} {H : B.Height} (G : C.Height) {U : Set ℝ}
  (E : Band 2 H.f G.f U)

lemma Window.edge {c : ℝ} {Y : Level 2 H.f c} {P : EndShift 3 H.f c}
    (W : H.Window Y P) {a s : ℝ}
    (ha : a ∈ Icc (c-2*W.δ) (c+2*W.δ)) (hu : a ∈ U)
    (he : ∀ x, W.track.go (x,a) = W.move (x,s)) :
    ∃ (L : Level 2 G.f a) (e : Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ L.Space),
      ∀ x, L.incl (e x) = E.e (W.move (x,s)) := by
  have A : Level 2 H.f a :=
    ⟨H.smooth,fun z hz => W.track_regular _ (by rwa [hz])⟩
  let L := E.level G.smooth hu A
  refine ⟨L,(W.track.face A ha).trans (E.face A L hu),fun x => ?_⟩
  exact congrArg E.e (he x)

namespace Peak.Reduction

variable {p : H.Peak} (r : p.Reduction)
  (hs : ∀ t : ℝ, 2*r.V.W.δ ≤ |t-p.c| → t ∈ U)

include hs

theorem below :
    ∃ (A : Stage G.f 1 2) (L : Level 2 G.f (p.c-2*r.V.W.δ))
      (e : p.Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ L.Space),
      G.Lower A (p.c-2*r.V.W.δ) ∧
      Across G.f (G.f A.x+A.d) (p.c-2*r.V.W.δ) A.waist (fun u => L.incl (e (p.T.core u))) ∧
      ∀ x, L.incl (e x) = E.e (r.V.W.move (x,-2)) := by
  have hp := r.V.W.pos
  have ha : p.c-2*r.V.W.δ ≤ p.c := by linarith
  have hv (t : ℝ) (ht : t ≤ p.c-2*r.V.W.δ) : t ∈ U :=
    hs t (le_abs.mpr (Or.inr (by linarith)))
  obtain ⟨A,hA,hf⟩ := (p.lower r.low ha).move G E (ha.trans p.inside.2.le)
    (fun t ht => hv _ ht.2) r.first
  obtain ⟨L,e,he⟩ := r.V.W.edge G E (left_mem_Icc.mpr (by linarith))
    (hv _ le_rfl) r.V.W.track_left
  refine ⟨A,L,e,hA,?_,he⟩
  simp only [he]
  exact hf

theorem above :
    ∃ (D : Stage G.f 2 1) (R : Level 2 G.f (p.c+2*r.V.W.δ))
      (e : p.Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ R.Space),
      G.Upper D (p.c+2*r.V.W.δ) ∧
      Across G.f (p.c+2*r.V.W.δ) (G.f D.x-D.d) (fun u => R.incl (e (p.U.core u))) D.footCircle ∧
      ∀ x, R.incl (e x) = E.e (r.V.W.move (x,2)) := by
  have hp := r.V.W.pos
  have ha : p.c ≤ p.c+2*r.V.W.δ := by linarith
  have hv (t : ℝ) (ht : p.c+2*r.V.W.δ ≤ t) : t ∈ U :=
    hs t (le_abs.mpr (Or.inl (by linarith)))
  obtain ⟨D,hD,hf⟩ := (p.upper ha r.high).move G E (fun t ht => hv _ ht.1) r.second
  obtain ⟨R,e,he⟩ := r.V.W.edge G E (right_mem_Icc.mpr (by linarith))
    (hv _ le_rfl) r.V.W.track_right
  refine ⟨D,R,e,hD,?_,he⟩
  simp only [he]
  exact hf

end Peak.Reduction
end TwoLink.External.FibreBody.Height
