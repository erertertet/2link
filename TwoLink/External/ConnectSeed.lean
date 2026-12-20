module

public import TwoLink.External.ConnectRadial

/-!
# A continuous joining arc with exact segments at the ends

Insert the marked path in the middle interval. The two completed
ends are disjoint embedded segments in the two coordinate charts.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}
    (A : M.Ends i) (p : Path A.start A.finish) {t : ℝ}

def seed (t : ℝ) :=
  if t ≤ -1/2 then A.side A.x t else
  if 1/2 ≤ t then A.side A.y t else (p.extend (t+1/2)).val

lemma seed_left (ht : t ≤ -1/2) : A.seed p t = A.side A.x t := ite_eq_left ht

lemma seed_right (ht : 1/2 ≤ t) : A.seed p t = A.side A.y t := by
  rw [seed,ite_eq_right (by linarith : ¬t ≤ -1/2),ite_eq_left ht]

lemma seed_mid (hl : -1/2 ≤ t) (hr : t ≤ 1/2) : A.seed p t = (p.extend (t+1/2)).val := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [A.seed_left _ le_rfl,show (-1/2 : ℝ) + 1/2 = 0 by norm_num,p.extend_zero]
    rw [side,show profile (-1/2) = 3/4 by norm_num [profile]]
    rfl
  rcases hr.eq_or_lt with rfl | hr
  · rw [A.seed_right _ le_rfl,show (1/2 : ℝ) + 1/2 = 1 by norm_num,p.extend_one]
    rw [side,show profile (1/2) = 3/4 by norm_num [profile]]
    rfl
  rw [seed,ite_eq_right hl.not_ge,ite_eq_right hr.not_ge]

lemma seed_left_germ (ht : t < -1/2) : A.seed p =ᶠ[𝓝 t] A.side A.x := by
  filter_upwards [gt_mem_nhds ht] with s hs
  exact A.seed_left p (le_of_lt hs)

lemma seed_right_germ (ht : 1/2 < t) : A.seed p =ᶠ[𝓝 t] A.side A.y := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact A.seed_right p (le_of_lt hs)

lemma seed_smooth (ht : t ∈ interval) (ho : 1/2 < |t|) : ContDiffAt ℝ ∞ (A.seed p) t := by
  have hs := (profile_small ht).le
  rcases lt_abs.mp ho with h | h
  · exact (A.side_smooth (A.right _ hs).1).congr_of_eventuallyEq (A.seed_right_germ p h)
  exact (A.side_smooth (A.left _ hs).1).congr_of_eventuallyEq (A.seed_left_germ p (by linarith))

lemma seed_deriv (ht : t ∈ interval) (ho : 1/2 < |t|) : deriv (A.seed p) t ≠ 0 := by
  have hs := (profile_small ht).le
  have hn : t ≠ 0 := abs_pos.mp (by linarith)
  rcases lt_abs.mp ho with h | h
  · rw [(A.seed_right_germ p h).deriv_eq]
    exact A.side_immersion (A.right _ hs).1 hn
  rw [(A.seed_left_germ p (by linarith : t < -1/2)).deriv_eq]
  exact A.side_immersion (A.left _ hs).1 hn

lemma seed_inj {s : ℝ} (hs : s ∈ interval) (ht : t ∈ interval)
    (ha : 1/2 < |s|) (hb : 1/2 < |t|) (he : A.seed p s = A.seed p t) : s = t := by
  have hs' := (profile_small hs).le
  have ht' := (profile_small ht).le
  rcases lt_abs.mp ha with h | h <;> rcases lt_abs.mp hb with k | k
  · rw [A.seed_right _ h.le,A.seed_right _ k.le] at he
    exact (A.side_inj (A.right _ hs').1 (A.right _ ht').1 he).resolve_right (by linarith)
  · rw [A.seed_right _ h.le,A.seed_left _ (by linarith : t ≤ -1/2)] at he
    exact (A.sep _ _ ht' hs' he.symm).elim
  · rw [A.seed_left _ (by linarith : s ≤ -1/2),A.seed_right _ k.le] at he
    exact (A.sep _ _ hs' ht' he).elim
  rw [A.seed_left _ (by linarith : s ≤ -1/2),A.seed_left _ (by linarith : t ≤ -1/2)] at he
  exact (A.side_inj (A.left _ hs').1 (A.left _ ht').1 he).resolve_right (by linarith)


lemma seed_continuous (ht : t ∈ interval) : ContinuousAt (A.seed p) t := by
  have hs := (profile_small ht).le
  have hl := (A.side_smooth (A.left _ hs).1).continuousAt
  have hr := (A.side_smooth (A.right _ hs).1).continuousAt
  have hm : ContinuousAt (fun u : ℝ => (p.extend (u+1/2)).val) t := by fun_prop
  apply continuousAt_iff_continuous_left_right.mpr
  constructor
  · rcases le_or_gt t (-1/2) with h | h
    · exact hl.continuousWithinAt.congr (fun _ hu => A.seed_left p (hu.trans h)) (A.seed_left p h)
    rcases le_or_gt t (1/2) with k | k
    · apply hm.continuousWithinAt.congr_of_eventuallyEq _ (A.seed_mid p h.le k)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
        with u hu hu'
      exact A.seed_mid p (le_of_lt hu') (hu.trans k)
    exact ((A.seed_smooth p ht (k.trans_le (le_abs_self _))).continuousAt).continuousWithinAt
  rcases le_or_gt (1/2) t with h | h
  · exact hr.continuousWithinAt.congr (fun _ hu => A.seed_right p (h.trans hu)) (A.seed_right p h)
  rcases le_or_gt (-1/2) t with k | k
  · apply hm.continuousWithinAt.congr_of_eventuallyEq _ (A.seed_mid p k h.le)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with u hu hu'
    exact A.seed_mid p (k.trans hu) (le_of_lt hu')
  exact ((A.seed_smooth p ht (by linarith [neg_le_abs t])).continuousAt).continuousWithinAt

lemma seed_size (hp : ∀ s, ‖(p s).val‖ ≤ 7/8) (ht : t ∈ interval) :
    ‖A.seed p t‖ ≤ 7/8 := by
  have hs := (profile_small ht).le
  rcases le_or_gt t (-1/2) with h | h
  · rw [A.seed_left _ h]
    exact (A.left _ hs).2.le
  rcases le_or_gt (1/2) t with k | k
  · rw [A.seed_right _ k]
    exact (A.right _ hs).2.le
  rw [A.seed_mid _ h.le k.le,p.extend_apply (show t+1/2 ∈ Icc (0:ℝ) 1 by
    constructor <;> linarith)]
  exact hp _

lemma seed_off (ht : t ∈ middle) : A.seed p t ∈ (⋃ j, (M.P j).locus)ᶜ := by
  have hs := (profile_small (middle_sub ht)).le
  have hn := A.nonzero (profile_pos ht).ne'
  rcases le_or_gt t (-1/2) with h | h
  · rw [A.seed_left _ h]
    exact end_off (A.left _ hs).1 hn
  rcases le_or_gt (1/2) t with k | k
  · rw [A.seed_right _ k]
    exact end_off (A.right _ hs).1 hn
  rw [A.seed_mid _ h.le k.le]
  exact (p.extend _).property

end TwoLink.External.Meridian.Trace.Ends
