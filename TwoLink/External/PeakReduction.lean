module

public import TwoLink.External.PeakWindow
public import TwoLink.External.HorizontalTube
public import TwoLink.External.CurveReduction
public import TwoLink.External.MorsePeakOnce

/-!
# Choosing a surgery circle that works for either framing

A single crossing permits cancellation. Disjoint curves can be changed
into a pair with one crossing, so zero has the next higher rank. All
larger intersection counts have their usual order.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

namespace Peak

def rank (n : ℕ) := if n = 0 then 1 else if n = 1 then 0 else n

lemma rank_lt {m n : ℕ} (h : 1 < n) (hm : m < n) : rank m < rank n := by
  unfold rank
  split_ifs <;> omega

variable {B : FibreBody} {H : B.Height} (p : H.Peak)

structure Reduction where
  P : EndShift 3 H.f p.c
  V : H.Horizontal p.Y P
  sign : V.s = -1
  E : p.Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ p.Y.Space
  twist : V.Z.Dehn E (-1)
  low : H.f p.A.x+2*p.A.d < p.c-2*V.W.δ
  high : p.c+2*V.W.δ < H.f p.D.x-2*p.D.d
  first : Across H.f (H.f p.A.x+p.A.d) (p.c-2*V.W.δ) p.A.waist
    (fun u => V.W.move (p.T.core u,-2))
  second : Across H.f (p.c+2*V.W.δ) (H.f p.D.x-p.D.d)
    (fun u => V.W.move (p.U.core u,2)) p.D.footCircle
  transverse : p.U.Transverse V.Z
  one : (p.U.trace ∩ V.Z.trace).ncard = 1
  round : p.T.Transverse V.Z
  round_lt : rank (p.T.trace ∩ V.Z.trace).ncard < rank p.count
  turned : p.T.Transverse (p.U.push E)
  turned_lt : rank (p.T.trace ∩ (p.U.push E).trace).ncard < rank p.count

theorem reduce (O : Curve.Orientation p.Y.Space) (h : p.count ≠ 1) :
    Nonempty p.Reduction := by
  obtain ⟨P⟩ := H.end_shift p.inside.2.le p.Y
  obtain ⟨W,hl,hr,ha,hb⟩ := p.window P
  have ht := p.meeting.first
  have hu := p.meeting.second
  by_cases he : p.count = 0
  · have hd := disjoint_iff_inter_eq_empty.mpr ((ncard_eq_zero p.finite).mp he)
    obtain ⟨Z,E,hZ,h₁,h₂,h₃,h₄,_,h₅,h₆,_,h₇⟩ :=
      Curve.Tube.reduce_disjoint O ht hu hd p.freeT p.freeU
    let V : H.Horizontal p.Y P := ⟨W,Z,hZ,-1,neg_ne_zero.mpr one_ne_zero⟩
    refine ⟨⟨P,V,rfl,E,h₃,hl,hr,ha,hb,h₁,h₂,h₄,?_,h₆,?_⟩⟩
    · change rank (p.T.trace ∩ Z.trace).ncard < _
      rw [h₅,he];decide
    rw [h₇,he];decide
  have hn : 1 < p.count := by omega
  obtain ⟨Z,E,hZ,h₁,h₂,h₃,h₄,_,h₅,h₆,_,h₇⟩ :=
    Curve.Tube.reduce O ht hu p.meeting.transverse hn p.freeT p.freeU
  let V : H.Horizontal p.Y P := ⟨W,Z,hZ,-1,neg_ne_zero.mpr one_ne_zero⟩
  exact ⟨⟨P,V,rfl,E,h₃,hl,hr,ha,hb,h₁,h₂,h₄,rank_lt hn h₅,h₆,rank_lt hn h₇⟩⟩

variable {p} (r : p.Reduction)

lemma Reduction.free : IsPreconnected r.V.Z.traceᶜ :=
  r.transverse.nonseparating p.meeting.second r.V.smooth
    (r.transverse.finite p.meeting.second r.V.smooth) r.one p.freeU

end Peak
end TwoLink.External.FibreBody.Height
