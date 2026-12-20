module

public import TwoLink.External.LevelSurface

/-!
# A full band around an interior regular level

Compactness excludes stray components near the reference value.
The time coordinate is the height difference from that value.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open Set Function Filter Topology Manifold Metric Morse
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} (H : B.Height) {c : ℝ} (Y : Level 2 H.f c) (P : EndShift 3 H.f c)

structure Window where
  δ : ℝ
  pos : 0 < δ
  lo : 0 < c - 8 * δ
  hi : c + 8 * δ < 1
  inj : InjOn (P.collar Y) (univ ×ˢ ball 0 (8*δ))
  product : ∀ p : Y.Space × ℝ, |p.2| < 8*δ →
    IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ (P.collar Y) p ∧
    H.f (P.collar Y p) = c + p.2
  full : ∀ x : B.X, |H.f x-c| < 8*δ → ∃ y : Y.Space, P.collar Y (y,H.f x-c) = x
  clear : ∀ x : B.X, |H.f x-c| < 8*δ → ¬Critical 3 H.f x

theorem window (hc : c ∈ Ioo 0 1) {r : ℝ} (hr : 0 < r) :
    ∃ W : H.Window Y P, 8*W.δ < r := by
  let _ := H.compact_space hc.2.le Y
  obtain ⟨s,hs,hj,hg⟩ := P.strip Y
  let U := P.collar Y '' (univ ×ˢ ball 0 s)
  have hl : H.f ⁻¹' {c} ⊆ _root_.interior U := by
    rw [← Y.range_incl]
    rintro _ ⟨y,rfl⟩
    have he := P.collar_local Y y
    have h₀ : (y,(0:ℝ)) ∈ (univ : Set Y.Space) ×ˢ ball 0 s := ⟨mem_univ _,mem_ball_self hs⟩
    have hm := (isOpen_univ.prod isOpen_ball).mem_nhds h₀
    have ht : Tendsto he.localInverse (𝓝 (P.collar Y (y,0))) (𝓝 (y,0)) := by
      simpa only [he.localInverse_left_inv he.localInverse_mem_target] using
        he.continuousAt_localInverse.tendsto
    rw [← P.collar_zero Y y]
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ht hm,he.localInverse_eventuallyEq_right] with x hx he'
    exact ⟨_,hx,he'⟩
  let K := B.K \ _root_.interior U
  have hk : IsCompact K := B.compact.diff isOpen_interior
  have ha : c ∉ H.f '' K := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hl he)
  have hb : c ∉ H.f '' points 3 H.f B.K := by
    rintro ⟨x,hx,he⟩
    exact Y.regular x he hx.2
  have hv : IsOpen ((H.f '' K)ᶜ ∩ (H.f '' points 3 H.f B.K)ᶜ) :=
    (hk.image H.smooth.continuous).isClosed.isOpen_compl.inter (H.finite.image _).isClosed.isOpen_compl
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds ⟨ha,hb⟩)
  let ε := min (min d s) (min r (min c (1-c)))
  have hp : 0 < ε := lt_min (lt_min hd hs) (lt_min hr (lt_min hc.1 (sub_pos.mpr hc.2)))
  let δ := ε/16
  have he : 8*δ < ε := by unfold δ; linarith
  have he' := he
  unfold ε at he'
  simp only [lt_min_iff] at he'
  obtain ⟨⟨hd₀,hs₀⟩,hr₀,hc₀,hc₁⟩ := he'
  have hu : c+8*δ < 1 := by linarith
  have hmem (x : B.X) (hx : |H.f x-c| < 8*δ) : x ∈ B.K :=
    (H.mem _).mpr (by linarith [(abs_lt.mp hx).2])
  have hnear (x : B.X) (hx : |H.f x-c| < 8*δ) : H.f x ∈ ball c d := by
    rw [mem_ball,Real.dist_eq]
    exact hx.trans hd₀
  refine ⟨⟨δ,by unfold δ; positivity,sub_pos.mpr hc₀,hu,
    hj.mono (prod_mono (Subset.rfl) (ball_subset_ball hs₀.le)),
    fun p hp => hg p (hp.trans hs₀),?_,?_⟩,hr₀⟩
  · intro x hx
    have hm : x ∈ _root_.interior U := by
      by_contra h
      exact (hd' (hnear x hx)).1 ⟨x,⟨hmem _ hx,h⟩,rfl⟩
    obtain ⟨⟨y,t⟩,hy,rfl⟩ := (interior_subset hm : x ∈ U)
    have ht : |t| < s := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hy.2
    refine ⟨y,?_⟩
    rw [(hg _ ht).2,add_sub_cancel_left]
  intro x hx h
  exact (hd' (hnear _ hx)).2 ⟨x,⟨hmem _ hx,h⟩,rfl⟩

end TwoLink.External.FibreBody.Height
