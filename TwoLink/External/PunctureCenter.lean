module

public import TwoLink.External.ComplementFacts
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A point from which each filling center is seen in isolation

Use a small open cap on one side of all the disks. The points on lines
from a fixed disk center through any of the disks have Hausdorff dimension
at most four, and each tangent plane has dimension three. The complement
of the union of those exceptional sets is therefore dense in the cap.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric

variable {m : ℕ} {L : TwoLink m} (D : SliceDisks L)

abbrev sourceBall := closedBall (0 : E 3) 1

def filled := ⋃ i, D.disk i '' sourceBall

lemma zero_mem : (0 : E 3) ∈ sourceBall := mem_closedBall_self zero_le_one

lemma disk_cont (i : Fin m) : ContinuousOn (D.disk i) sourceBall :=
  fun x hx => (D.smooth i x hx).continuousAt.continuousWithinAt

lemma compact_filled : IsCompact (filled D) :=
  isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn (disk_cont D i)

lemma center_inside (i : Fin m) : ‖D.disk i 0‖ < 1 := by
  simpa [mem_ball] using D.inside i (mem_ball_self zero_lt_one)

lemma disk_inj {i j : Fin m} {x y : E 3} (hx : x ∈ sourceBall) (hy : y ∈ sourceBall)
    (he : D.disk i x = D.disk j y) : i = j ∧ x = y := by
  have hij : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (D.disjoint h) ⟨x,hx,he⟩ ⟨y,hy,rfl⟩
  subst j
  exact ⟨rfl,D.inj i hx hy he⟩

lemma cap (hm : 2 ≤ m) :
    ∃ (h : E 5 →L[ℝ] ℝ) (U : Set (E 5)), IsOpen U ∧ U.Nonempty ∧ U ⊆ ball 0 1 ∧
      ∀ p ∈ U, ∀ y ∈ filled D, 0 < h (y-p) := by
  obtain ⟨v,hv⟩ := complement_nonempty hm L
  let h := innerSL ℝ v.val
  have hv₁ : ‖v.val‖ = 1 := by simp
  have hh {y : E 5} (hy : y ∈ filled D) : h y < 1 := by
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    have hnorm : ‖D.disk i x‖ ≤ 1 ∧ D.disk i x ≠ v.val := by
      rcases (mem_closedBall.mp hx).lt_or_eq with hl | he
      · have hi : ‖D.disk i x‖ < 1 := by
          simpa [mem_ball] using D.inside i (mem_ball.mpr hl)
        exact ⟨hi.le,fun e => hi.ne ((congrArg norm e).trans hv₁)⟩
      · let z : Sphere 2 := ⟨x,mem_sphere.mpr he⟩
        rw [show D.disk i x = (L.component i z).val from D.boundary i z]
        exact ⟨by simp,fun e => hv (mem_iUnion.mpr ⟨i,z,Subtype.ext e⟩)⟩
    have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnorm.2.symm))
    rw [norm_sub_sq_real,hv₁] at hn
    change inner ℝ v.val (D.disk i x) < 1
    nlinarith [hnorm.1,norm_nonneg (D.disk i x)]
  have ne : (filled D).Nonempty := ⟨_,mem_iUnion.mpr ⟨⟨0,by omega⟩,0,zero_mem,rfl⟩⟩
  obtain ⟨z,hz,hmx⟩ := (compact_filled D).exists_isMaxOn ne h.continuous.continuousOn
  let U := ball (0 : E 5) 1 ∩ {p | h z < h p}
  refine ⟨-h,U,isOpen_ball.inter (isOpen_lt continuous_const h.continuous),?_,
    inter_subset_left,?_⟩
  · have hc : v.val ∈ closure (ball (0 : E 5) 1) := by
      rw [closure_ball _ one_ne_zero]
      simp
    have h₁ : h v.val = 1 := by
      change inner ℝ v.val v.val = 1
      rw [real_inner_self_eq_norm_sq,hv₁,one_pow]
    exact ((mem_closure_iff_frequently.mp hc).and_eventually
      (h.continuous.continuousAt.eventually (lt_mem_nhds ((hh hz).trans_eq h₁.symm)))).exists
  · intro p hp y hy
    change 0 < -h (y-p)
    rw [map_sub,neg_sub]
    exact sub_pos.mpr ((hmx hy).trans_lt hp.2)

def lines (i j : Fin m) := (fun q : E 3 × ℝ =>
    D.disk i 0 + q.2 • (D.disk j q.1 - D.disk i 0)) '' (sourceBall ×ˢ Set.univ)

def tangent (i : Fin m) :=
  Set.range (fun x => D.disk i 0 + fderiv ℝ (D.disk i) 0 x)

def bad := ⋃ i, tangent D i ∪ ⋃ j, lines D i j

private lemma lines_dim (i j : Fin m) : dimH (lines D i j) ≤ 4 := by
  let f (q : E 3 × ℝ) := D.disk i 0 + q.2 • (D.disk j q.1 - D.disk i 0)
  have hf : DifferentiableOn ℝ f (sourceBall ×ˢ univ) := by
    intro x hx
    have h : DifferentiableAt ℝ (fun q : E 3 × ℝ => D.disk j q.1) x :=
      ((D.smooth j _ hx.1).differentiableAt (by simp)).comp x differentiableAt_fst
    apply DifferentiableAt.differentiableWithinAt
    unfold f
    exact (differentiableAt_const _).add (differentiableAt_snd.smul (h.sub
      (differentiableAt_const _)))
  apply hf.dimH_image_le.trans
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,finrank_euclideanSpace_fin,
    Module.finrank_self]
  norm_num

private lemma tangent_dim (i : Fin m) : dimH (tangent D i) ≤ 3 := by
  have h : Differentiable ℝ (fun x => D.disk i 0 + fderiv ℝ (D.disk i) 0 x) := by fun_prop
  apply h.dimH_range_le.trans
  rw [finrank_euclideanSpace_fin]
  norm_num

lemma good_dense : Dense (bad D)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  apply lt_of_le_of_lt (b := 4) _ (by rw [finrank_euclideanSpace_fin]; norm_num)
  rw [bad,dimH_iUnion]
  refine iSup_le fun i => ?_
  rw [dimH_union,dimH_iUnion]
  exact max_le ((tangent_dim D i).trans (by norm_num)) (iSup_le (lines_dim D i))

/-- Perspective coordinates with a common positive height and distinct
regular projected germs at all centers. -/
structure View (D : SliceDisks L) where
  p : E 5
  inside : p ∈ ball (0 : E 5) 1
  h : E 5 →L[ℝ] ℝ
  pos : ∀ i, ∀ x ∈ sourceBall, 0 < h (D.disk i x - p)
  outside : p ∉ bad D

lemma exists_view (hm : 2 ≤ m) : Nonempty (View D) := by
  obtain ⟨h,U,ho,hn,hb,hp⟩ := cap D hm
  obtain ⟨p,hg,hu⟩ := (good_dense D).exists_mem_open ho hn
  exact ⟨⟨p,hb hu,h,fun i x hx => hp _ hu _ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩),hg⟩⟩

end TwoLink.External.Puncture
