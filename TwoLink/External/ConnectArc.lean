module

public import TwoLink.External.ConnectSeed

/-!
# A smooth embedded joining arc with fixed end charts

The complement of all the levels is open, including where the
target of the marked map need not be Hausdorff. The compact
middle subarc therefore has room for both approximation and
straight-line interpolation.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology ContDiff unitInterval
open Set Function Metric Filter MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}

lemma open_exterior (M : Trace L) : IsOpen ((⋃ j, (M.P j).locus)ᶜ : Set (E 5)) := by
  refine isOpen_compl_iff.mpr (isClosed_iUnion_of_finite ?_)
  intro j
  have he : (M.P j).locus = M.f ⁻¹' {center M.a j} := Set.ext fun x => M.fibre j x
  rw [he]
  exact (center_closed M.a j).preimage M.f.continuous

namespace Ends

variable (A : M.Ends i)

structure Arc where
  p : Path A.start A.finish
  null : Null M.mapOff p A.common
  g : ℝ → E 5
  smooth : ∀ t ∈ interval, ContDiffAt ℝ ∞ g t
  inj : InjOn g interval
  regular : ∀ t ∈ interval, deriv g t ≠ 0
  size : ∀ t ∈ interval, ‖g t‖ < 9/10
  fixed : ∀ t, 3/4 ≤ |t| → g t = A.seed p t
  clear : ∀ t ∈ middle, ∀ s : I, A.seed p t + (s:ℝ) • (g t - A.seed p t) ∈
    (⋃ j, (M.P j).locus)ᶜ

theorem arc (h : M.Marked) : Nonempty A.Arc := by
  obtain ⟨p,hp,hn⟩ := A.route h
  have hc : ContinuousOn (A.seed p) middle := fun _ ht =>
    (A.seed_continuous p (middle_sub ht)).continuousWithinAt
  have hk : IsCompact (A.seed p '' middle) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨r,hr,hb⟩ := hk.exists_cthickening_subset_open M.open_exterior
    (image_subset_iff.mpr fun _ ht => A.seed_off p ht)
  obtain ⟨g,hg,hs,hd,he,ha⟩ := smooth_arc (lt_min hr (by norm_num : (0:ℝ) < 1/40))
    (fun _ ht => A.seed_continuous p ht)
    (fun _ ht => A.seed_smooth p ht)
    (fun _ hs _ ht => A.seed_inj p hs ht)
    (fun _ ht => A.seed_deriv p ht)
  refine ⟨⟨p,hn,g,hs,hg,hd,?_,he,?_⟩⟩
  · intro t ht
    have hh := (lt_min_iff.mp (ha t ht)).2
    linarith [A.seed_size p hp ht,norm_le_norm_sub_add (g t) (A.seed p t)]
  intro t ht s
  apply hb
  apply mem_cthickening_of_dist_le _ (A.seed p t) _ _ (mem_image_of_mem _ ht)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans
    (lt_min_iff.mp (ha t (middle_sub ht))).1.le

namespace Arc

variable {A} (B : A.Arc) {t : ℝ}

lemma off (ht : t ∈ middle) : B.g t ∈ (⋃ j, (M.P j).locus)ᶜ := by
  simpa using B.clear t ht 1

lemma left (ht : t ≤ -3/4) : B.g t = A.side A.x t := by
  rw [B.fixed t (by linarith [neg_le_abs t]),A.seed_left _ (by linarith : t ≤ -1/2)]

lemma right (ht : 3/4 ≤ t) : B.g t = A.side A.y t := by
  rw [B.fixed t (ht.trans (le_abs_self _)),A.seed_right _ (by linarith : 1/2 ≤ t)]

lemma source : B.g (-1) = A.x.val := by
  rw [B.left (by norm_num : (-1:ℝ) ≤ -3/4),side,show profile (-1) = 0 by norm_num [profile],
    show A.J (0,0) = 0 from map_zero _]
  exact (end_zero A.x).2

lemma target : B.g 1 = A.y.val := by
  rw [B.right (by norm_num : (3:ℝ)/4 ≤ 1),side,show profile 1 = 0 by norm_num [profile],
    show A.J (0,0) = 0 from map_zero _]
  exact (end_zero A.y).2

lemma hits (ht : t ∈ interval) (hn : t ≠ -1) (hp : t ≠ 1) :
    B.g t ∈ (⋃ j, (M.P j).locus)ᶜ := by
  have hs : profile t ≠ 0 := by
    intro he
    unfold profile at he
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : t^2 = (1:ℝ)^2)).elim hp hn
  rcases le_or_gt t (-3/4) with h | h
  · rw [B.left h]
    exact end_off (A.left _ (profile_small ht).le).1 (A.nonzero hs)
  rcases le_or_gt (3/4) t with k | k
  · rw [B.right k]
    exact end_off (A.right _ (profile_small ht).le).1 (A.nonzero hs)
  exact B.off ⟨by linarith,by linarith⟩

end Arc
end Ends
end TwoLink.External.Meridian.Trace
