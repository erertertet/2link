module

public import TwoLink.External.PeakSide

/-!
# Carrying either marked stage along a height-preserving identification
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B C : FibreBody} {H : B.Height} (G : C.Height) {c : ℝ}
  {A : Stage H.f 1 2} {D : Stage H.f 2 1} {U : Set ℝ} (E : Band 2 H.f G.f U)

lemma transport_only {x : B.X} {a b : ℝ} (hs : Icc a b ⊆ U)
    (hu : ∀ z, H.f z ∈ Icc a b → Critical 3 H.f z → z = x) :
    ∀ y, G.f y ∈ Icc a b → Critical 3 G.f y → y = E.e x := by
  intro y hy ht
  have hm := E.target y (hs hy)
  have he := hu (E.e.symm y) (by rwa [E.back hm]) ((E.reverse_critical G.smooth hm).mpr ht)
  rw [← he]
  exact (E.e.right_inv hm).symm

lemma Lower.move (h : H.Lower A c) (hc : c ≤ 1)
    (hs : Icc (H.f A.x-2*A.d) c ⊆ U)
    {β : Sphere 1 → B.X} (ha : Across H.f (H.f A.x+A.d) c A.waist β) :
    ∃ A' : Stage G.f 1 2, G.Lower A' c ∧
      Across G.f (G.f A'.x+A'.d) c A'.waist (E.e ∘ β) := by
  have hp := A.positive
  have hg := h.gap
  have hb : H.f A.x+A.d ≤ c := by linarith
  have hk := hb.trans hc
  obtain ⟨A',hx,hd,hv,he⟩ := E.stage A G.smooth
    ((Icc_subset_Icc le_rfl hg.le).trans hs) (G.compact_band _ hk)
    (fun z hz => h.only z ⟨hz.1,hz.2.trans hb⟩)
  have Y : Level 2 H.f c := ⟨H.smooth,fun z hz => h.regular z (by rw [hz];exact ⟨hb,le_rfl⟩)⟩
  obtain ⟨L⟩ := H.end_shift hk A.B
  obtain ⟨R⟩ := H.end_shift hc Y
  have hw : A'.waist = E.e ∘ A.waist := funext (fun u => A.waist_time u E hd he)
  refine ⟨A',⟨by rw [hd,hv];exact h.low,by rw [hd,hv];exact hg,?_⟩,?_⟩
  · rw [hv,hd,hx]
    exact transport_only G E ((Icc_subset_Icc (by linarith) le_rfl).trans hs) h.only
  rw [hd,hv,hw]
  exact ha.move E ((Icc_subset_Icc (by linarith) le_rfl).trans hs) A.B Y L R
    G.smooth (G.compact_band _ hc) h.regular

lemma Upper.move (h : H.Upper D c)
    (hs : Icc c (H.f D.x+2*D.d) ⊆ U)
    {β : Sphere 1 → B.X} (ha : Across H.f c (H.f D.x-D.d) β D.footCircle) :
    ∃ D' : Stage G.f 2 1, G.Upper D' c ∧
      Across G.f c (G.f D'.x-D'.d) (E.e ∘ β) D'.footCircle := by
  have hp := D.positive
  have hg := h.gap
  have hb : c ≤ H.f D.x-D.d := by linarith
  have hk : H.f D.x-D.d ≤ 1 := by linarith [h.high]
  obtain ⟨D',hx,hd,hv,he⟩ := E.stage D G.smooth
    ((Icc_subset_Icc hg.le le_rfl).trans hs) (G.compact_band _ h.high.le)
    (fun z hz => h.only z ⟨hb.trans hz.1,hz.2⟩)
  have Y : Level 2 H.f c := ⟨H.smooth,fun z hz => h.regular z (by rw [hz];exact ⟨le_rfl,hb⟩)⟩
  obtain ⟨L⟩ := H.end_shift (hb.trans hk) Y
  obtain ⟨R⟩ := H.end_shift hk D.A
  have hw : D'.footCircle = E.e ∘ D.footCircle := funext (fun u => D.foot_time u E hd he)
  refine ⟨D',⟨by rw [hd,hv];exact h.high,by rw [hd,hv];exact hg,?_⟩,?_⟩
  · rw [hv,hd,hx]
    exact transport_only G E ((Icc_subset_Icc le_rfl (by linarith)).trans hs) h.only
  rw [hd,hv,hw]
  exact ha.move E ((Icc_subset_Icc le_rfl (by linarith)).trans hs) Y D.A L R
    G.smooth (G.compact_band _ hk) h.regular

end TwoLink.External.FibreBody.Height
