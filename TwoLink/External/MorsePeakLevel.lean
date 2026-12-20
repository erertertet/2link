module

public import TwoLink.External.MorsePeakTube
public import TwoLink.External.MorseMergeReduced
public import TwoLink.External.Sphere

/-!
# Short stages and regular transport for a fixed Morse height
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

theorem between (A : Level 2 H.f a) (D : Level 2 H.f b) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ z ∈ H.events, a < H.f z → H.f z < b → False) :
    Nonempty (A.Space ≃ₜ D.Space) := by
  have hr (z : B.X) (hz : H.f z ∈ Icc a b) (hc : Critical 3 H.f z) : False := by
    have h₁ := hz.1.lt_of_ne fun he => A.regular z he.symm hc
    have h₂ := hz.2.lt_of_ne fun he => D.regular z he hc
    exact hs _ ⟨(H.mem z).mpr (hz.2.trans hb),hc⟩ h₁ h₂
  obtain ⟨T⟩ := regular_band H.smooth (H.compact_band _ hb) hr
  exact ⟨(A.transport D T (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).toHomeomorph⟩

theorem place (N : Normal 3 H.f x) (hx : x ∈ H.events)
    (hi : N.index = k) (hj : 3-N.index = l) (ha : a < H.f x) (hb : H.f x < b) :
    ∃ A : Stage H.f k l, A.x = x ∧ a < H.f A.x-A.d ∧ H.f A.x+A.d < b ∧
      ∀ z ∈ H.events, H.f z ∈ Icc (H.f A.x-A.d) (H.f A.x+A.d) → z = A.x := by
  have h (z : B.X) (hz : z ∈ H.events \ {x}) : H.f z < H.f x ∨ H.f x < H.f z :=
    lt_or_gt_of_ne fun e => hz.2 (H.distinct hz.1 hx e)
  obtain ⟨p,hp,hg⟩ := Sort.uniform_gap H.finite.sdiff h
  let r := min (min p (1-H.f x)) (min (H.f x-a) (b-H.f x))
  have hr : 0 < r := lt_min (lt_min hp (sub_pos.mpr (event_lt hx)))
    (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have h₁ : r ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : r ≤ 1-H.f x := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : r ≤ H.f x-a := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : r ≤ b-H.f x := (min_le_right _ _).trans (min_le_right _ _)
  have hu (z : B.X) (hz : H.f z ∈ Icc (H.f x-r) (H.f x+r)) (hc : Critical 3 H.f z) :
      z = x := by
    have ht : z ∈ H.events := ⟨(H.mem _).mpr (by linarith [hz.2]),hc⟩
    by_contra hn
    rcases hg _ ⟨ht,hn⟩ with he|he <;> linarith [hz.1,hz.2]
  obtain ⟨A,he,hd⟩ := N.small_stage hi hj H.smooth hr
    (H.compact_band _ (by linarith)) hu
  refine ⟨A,he,?_,?_,?_⟩ <;> rw [he]
  · linarith
  · linarith
  exact fun z hz h' => hu z ⟨by linarith [h'.1],by linarith [h'.2]⟩ hz.2

lemma Reduced.global (hr : H.Reduced ι) (hx : x ∈ H.events) (hi : ι x = 0) :
    ∀ z, H.f x ≤ H.f z := by
  obtain ⟨w,hw,hm⟩ := H.exists_minimum
  obtain ⟨N,hN⟩ := hr.indices _ hw
  rw [hr.bottom.unique ⟨hx,hi⟩ ⟨hw,hN.symm.trans (index_zero N hm)⟩]
  exact hm

lemma born (A : Stage H.f 0 3) (h : ∀ z, H.f A.x ≤ H.f z) :
    Nonempty (Sphere 2 ≃ₜ A.B.Space) := by
  have : IsEmpty A.A.Space := ⟨fun z => by
    have he := (h _).trans_eq (A.A.height z)
    linarith [A.positive]⟩
  exact ⟨(Homeomorph.emptySum (Sphere 2) A.A.Space).symm.trans
    A.crossing.birth.diffeo.toHomeomorph⟩


lemma rim_connected (H : B.Height) : PreconnectedSpace H.top.Space := by
  let _ := simplyConnected_sphere (n := 2) le_rfl
  let j (v : Sphere 2) := H.top.point (B.c (v,0)) ((H.boundary _).mp (B.rim_frontier v))
  have hj : Continuous j := by
    apply H.top.incl_embedding.isInducing.continuous_iff.mpr
    exact continuous_iff_continuousAt.mpr fun v =>
      (B.smooth v).self_of_nhds.continuousAt.comp (f := fun x => (x,0))
        (continuous_id.prodMk continuous_const).continuousAt
  have hs : Surjective j := by
    intro z
    obtain ⟨v,hv⟩ := B.boundary ▸ H.top_boundary z
    exact ⟨v,H.top.injective hv⟩
  exact (hs.connectedSpace hj).toPreconnectedSpace

lemma Reduced.start (hr : H.Reduced ι) (Y : Level 2 H.f c)
    (hc : c ≤ 1) (hx : x ∈ H.events) (h₀ : ι x = 0) (hl : H.f x < c)
    (hs : ∀ z ∈ H.events, H.f z < c → ι z = 0) :
    Nonempty (Sphere 2 ≃ₜ Y.Space) := by
  obtain ⟨N,hN⟩ := hr.indices _ hx
  have hi := hN.trans h₀
  obtain ⟨A,hA,_,hh,_⟩ := place N hx hi (show 3-N.index = 3 by omega) (H.pos x) hl
  obtain ⟨e⟩ := born A (by rw [hA];exact hr.global hx h₀)
  obtain ⟨d⟩ := between A.B Y hh.le hc (by
    intro z hz hl' hu
    have he := hr.bottom.unique ⟨hz,hs _ hz hu⟩ ⟨hx,h₀⟩
    rw [← hA] at he
    rw [he] at hl'
    linarith [A.positive])
  exact ⟨e.trans d⟩

end TwoLink.External.FibreBody.Height
