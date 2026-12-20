module

public import TwoLink.External.Peak
public import TwoLink.External.LevelMove

/-!
# A regular window compatible with both marked passages

Choose the two passages using the same prescribed shift at the middle
level. Compactness makes both collar equations uniform. Restricting
their tracks then gives the required transport to the edges of any
sufficiently small window.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Peak

open Set Function Filter Topology Metric Manifold Morse
open scoped Topology ContDiff Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

lemma uniform_collar {X : Type} [TopologicalSpace X] [CompactSpace X]
    {c : ℝ} {Q : X × ℝ → Prop} (h : ∀ x, ∀ᶠ q in 𝓝 (x,c), Q q) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t-c| < r → ∀ x, Q (x,t) := by
  have hs : univ ×ˢ {c} ⊆ _root_.interior {q | Q q} := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = c at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨U,V,_,ho,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hs
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv (mem_singleton c)))
  exact ⟨r,hr,fun t ht x => interior_subset (hsub
    (show (x,t) ∈ U ×ˢ V from ⟨hu (mem_univ _),hh (by rwa [mem_ball,Real.dist_eq])⟩))⟩

variable {B : FibreBody} {H : B.Height} (p : H.Peak)

theorem window (P : EndShift 3 H.f p.c) :
    ∃ W : H.Window p.Y P,
      H.f p.A.x + 2*p.A.d < p.c-2*W.δ ∧ p.c+2*W.δ < H.f p.D.x - 2*p.D.d ∧
      Across H.f (H.f p.A.x+p.A.d) (p.c-2*W.δ) p.A.waist
        (fun u => W.move (p.T.core u,-2)) ∧
      Across H.f (p.c+2*W.δ) (H.f p.D.x-p.D.d)
        (fun u => W.move (p.U.core u,2)) p.D.footCircle := by
  have ha : H.f p.A.x + p.A.d ≤ 1 := by linarith [p.A.positive,p.lo,p.inside.2]
  have hb : H.f p.D.x - p.D.d ≤ 1 := by linarith [p.D.positive,p.pair.high]
  obtain ⟨L⟩ := H.end_shift ha p.A.B
  obtain ⟨R⟩ := H.end_shift hb p.D.A
  obtain ⟨Q,hQ⟩ := p.meeting.left p.A.B p.Y L P
  obtain ⟨S,hS⟩ := p.meeting.right p.Y p.D.A P R
  let _ := H.compact_space ha p.A.B
  let _ := H.compact_space p.inside.2.le p.Y
  obtain ⟨l,hl,hh⟩ := uniform_collar Q.finish
  obtain ⟨r,hr,hk⟩ := uniform_collar S.start
  have h₁ := sub_pos.mpr p.lo
  have h₂ := sub_pos.mpr p.hi
  obtain ⟨W,hW⟩ := H.window p.Y P p.inside (lt_min (lt_min h₁ h₂) (lt_min hl hr))
  obtain ⟨hlo,hhi⟩ := lt_min_iff.mp hW
  obtain ⟨hA,hB⟩ := lt_min_iff.mp hlo
  obtain ⟨hL,hR⟩ := lt_min_iff.mp hhi
  have hp := W.pos
  have h₃ : H.f p.A.x + 2*p.A.d < p.c-2*W.δ := by linarith
  have h₄ : p.c+2*W.δ < H.f p.D.x - 2*p.D.d := by linarith
  have h₅ : H.f p.A.x + p.A.d < p.c-2*W.δ := by linarith [p.A.positive]
  have h₆ : p.c+2*W.δ < H.f p.D.x - p.D.d := by linarith [p.D.positive]
  refine ⟨W,h₃,h₄,?_,?_⟩
  · have ht : p.c-2*W.δ ≤ p.c := by linarith
    let G := Q.track.restrict (Icc_subset_Icc le_rfl ht)
    apply G.across h₅ (H.compact_band _ (ht.trans p.inside.2.le))
    · exact fun _ hx => p.pair.regular _ ⟨hx.1,hx.2.trans (by linarith)⟩
    intro u
    obtain ⟨v,hv,he⟩ := hQ u
    refine ⟨v,(Q.start_eq v).trans hv,?_⟩
    have hx : |p.c-2*W.δ-p.c| < l := abs_lt.mpr ⟨by linarith,by linarith⟩
    change Q.go (v,p.c-2*W.δ) = _
    rw [hh _ hx v]
    change P.lift.go (p.Y.incl (Q.e v),p.c-2*W.δ-p.c) =
      P.lift.go (p.Y.incl (p.T.core u),W.δ*(-2))
    exact congrArg P.lift.go (Prod.ext he (by dsimp;ring))
  · have ht : p.c ≤ p.c+2*W.δ := by linarith
    let G := S.track.restrict (Icc_subset_Icc ht le_rfl)
    apply G.across h₆ (H.compact_band _ hb)
    · exact fun _ hx => p.pair.regular _ ⟨(by linarith [h₅,hx.1]),hx.2⟩
    intro u
    obtain ⟨v,hv,he⟩ := hS u
    refine ⟨v,?_,(S.finish_eq v).trans he⟩
    have hx : |p.c+2*W.δ-p.c| < r := abs_lt.mpr ⟨by linarith,by linarith⟩
    change S.go (v,p.c+2*W.δ) = _
    rw [hk _ hx v]
    change P.lift.go (p.Y.incl v,p.c+2*W.δ-p.c) =
      P.lift.go (p.Y.incl (p.U.core u),W.δ*2)
    exact congrArg P.lift.go (Prod.ext hv (by dsimp;ring))

end TwoLink.External.FibreBody.Height.Peak
