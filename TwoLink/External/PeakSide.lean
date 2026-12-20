module

public import TwoLink.External.Peak

/-!
# The two sides of a marked pair

Each stage is isolated all the way to a specified regular value. This
allows the two stages to be moved separately and recombined afterwards.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} (H : B.Height) {c r : ℝ}

structure Lower (A : Stage H.f 1 2) (t : ℝ) : Prop where
  low : 0 < H.f A.x-A.d
  gap : H.f A.x+2*A.d < t
  only : ∀ z, H.f z ∈ Icc (H.f A.x-A.d) t → Critical 3 H.f z → z = A.x

structure Upper (D : Stage H.f 2 1) (t : ℝ) : Prop where
  high : H.f D.x+D.d < 1
  gap : t < H.f D.x-2*D.d
  only : ∀ z, H.f z ∈ Icc t (H.f D.x+D.d) → Critical 3 H.f z → z = D.x

variable {H} {A : Stage H.f 1 2} {D : Stage H.f 2 1}

lemma Lower.pair (h : H.Lower A c) (k : H.Upper D c) : A.Consecutive D := by
  refine ⟨(A.N.converse H.smooth).1,(D.N.converse H.smooth).1,h.low,k.high,
    by linarith [h.gap,k.gap,A.positive,D.positive],H.compact_band _ k.high.le,?_⟩
  intro z hz ht
  rcases le_total (H.f z) c with u|u
  · exact .inl (h.only _ ⟨hz.1,u⟩ ht)
  exact .inr (k.only _ ⟨u,hz.2⟩ ht)

lemma Lower.regular (h : H.Lower A c) (z : B.X)
    (hz : H.f z ∈ Icc (H.f A.x+A.d) c) : ¬ Critical 3 H.f z := by
  intro ht
  obtain rfl := h.only z ⟨by linarith [hz.1,A.positive],hz.2⟩ ht
  linarith [hz.1,A.positive]

lemma Upper.regular (h : H.Upper D c) (z : B.X)
    (hz : H.f z ∈ Icc c (H.f D.x-D.d)) : ¬ Critical 3 H.f z := by
  intro ht
  obtain rfl := h.only z ⟨hz.1,by linarith [hz.2,D.positive]⟩ ht
  linarith [hz.2,D.positive]

lemma Upper.extend (h : H.Upper D c) (hl : r ≤ c)
    (hr : ∀ z, H.f z ∈ Icc r c → ¬ Critical 3 H.f z) : H.Upper D r := by
  refine ⟨h.high,hl.trans_lt h.gap,fun z hz ht => ?_⟩
  exact h.only _ ⟨le_of_not_ge (fun h => hr z ⟨hz.1,h⟩ ht),hz.2⟩ ht

namespace Peak
variable (p : H.Peak)

lemma lower (hl : H.f p.A.x+2*p.A.d < r) (hr : r ≤ p.c) : H.Lower p.A r := by
  refine ⟨p.pair.low,hl,fun z hz ht => ?_⟩
  refine (p.pair.only _ ⟨hz.1,by linarith [hz.2,p.hi,p.D.positive]⟩ ht).resolve_right ?_
  rintro rfl
  linarith [hz.2,p.hi,p.D.positive]

lemma upper (hl : p.c ≤ r) (hr : r < H.f p.D.x-2*p.D.d) : H.Upper p.D r := by
  refine ⟨p.pair.high,hr,fun z hz ht => ?_⟩
  refine (p.pair.only _ ⟨by linarith [hz.1,p.lo,p.A.positive],hz.2⟩ ht).resolve_left ?_
  rintro rfl
  linarith [hz.1,p.lo,p.A.positive]

end Peak
end TwoLink.External.FibreBody.Height
