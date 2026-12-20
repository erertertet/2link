module

public import TwoLink.External.RoundBand
public import TwoLink.External.BandCircle
public import TwoLink.External.LevelMove

/-!
# Small stages retaining a specified normal chart

Besides the center and index, keep the actual parametrization on
the chart. This matters for identifying the belt and attaching
circles after rounding.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {x y : B.X} {ι : B.X → ℕ}
  {a b c : ℝ} {k l : ℕ}

theorem prescribed_stage (N : Normal 3 H.f x) (hx : x ∈ H.events)
    (hi : N.index = k) (hj : 3-N.index = l) {p : ℝ} (hp : 0 < p) :
    ∃ A : Stage H.f k l, A.x = x ∧ A.d < p ∧
      ∀ z ∈ N.e.source, ∀ w, HEq (N.e z) w → A.chart.symm w = z := by
  subst k l
  have h (z : B.X) (hz : z ∈ H.events \ {x}) : H.f z < H.f x ∨ H.f x < H.f z :=
    lt_or_gt_of_ne fun e => hz.2 (H.distinct hz.1 hx e)
  obtain ⟨q,hq,hg⟩ := Sort.uniform_gap H.finite.sdiff h
  let r := min p (min q (1-H.f x))
  have hr : 0 < r := lt_min hp (lt_min hq (sub_pos.mpr (event_lt hx)))
  have h₁ : r ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : r ≤ 1-H.f x := (min_le_right _ _).trans (min_le_right _ _)
  have he (z : B.X) (hz : H.f z ∈ Icc (H.f x-r) (H.f x+r)) (hc : Critical 3 H.f z) :
      z = x := by
    have ht : z ∈ H.events := ⟨(H.mem _).mpr (by linarith [hz.2]),hc⟩
    by_contra hn
    rcases hg _ ⟨ht,hn⟩ with he|he <;> linarith [hz.1,hz.2]
  obtain ⟨d,hd,⟨P⟩⟩ := N.small_product H.smooth hr (H.compact_band _ (by linarith)) he
  have hs : Icc (H.f x-d) (H.f x+d) ⊆ Icc (H.f x-r) (H.f x+r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h (z : _) (hz : H.f z ∈ Icc (H.f x-d) (H.f x+d)) := he z (hs hz)
  refine ⟨⟨x,N,rfl,rfl,d,Normal.lowerLevel H.smooth P.fits.1 h,
    Normal.upperLevel H.smooth P.fits.1 h,P⟩,rfl,hd.trans_le (min_le_left _ _),?_⟩
  intro z hz w hw
  rw [← eq_of_heq hw]
  exact N.e.left_inv hz

end TwoLink.External.FibreBody.Height
