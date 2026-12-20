module

public import TwoLink.External.FrameSphere
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Extending the straightening rotations across a disk

Choose an omitted direction for a family of unit vectors on the sphere.
Its linear interpolation with zero still omits that direction throughout
the disk. This gives a family of invertible changes of basis defined on
the whole disk, straightening the given nonzero field on the boundary.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Disk

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {m n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def bump (m : ℕ) : ContDiffBump (0 : E (m+1)) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def spread (a : Sphere m → F) (c : F) (z : E (m+1)) :=
  (1 - bump m z) • a (angle z) + bump m z • c

lemma spread_smooth {a : Sphere m → F} (ha : Smooth a) (c : F) :
    ContDiff ℝ ∞ (spread a c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds 0 (bump m).rIn_pos] with z hz
    simp [spread,(bump m).one_of_mem_closedBall hz]
  have h := contMDiffAt_iff_contDiffAt.mp ((ha _).comp z (angle_smooth hz))
  have hb : ContDiffAt ℝ ∞ (bump m) z := (bump m).contDiffAt
  exact ((contDiffAt_const.sub hb).smul h).add (hb.smul contDiffAt_const)

@[simp] lemma spread_val (a : Sphere m → F) (c : F) (p : Sphere m) :
    spread a c p.val = a p := by
  have h : bump m p.val = 0 := (bump m).zero_of_le_dist (by simp [bump])
  simp [spread,h]

lemma spread_ne {a : Sphere m → E n} (hu : ∀ x, ‖a x‖ = 1)
    {b : E n} (hb : ‖b‖ = 1) (h : ∀ x, a x ≠ b) (z : E (m+1)) :
    spread a 0 z ≠ b := by
  intro he
  have hh := congrArg norm he
  have ht : 0 ≤ 1 - bump m z := sub_nonneg.mpr (bump m).le_one
  rw [spread,smul_zero,add_zero,norm_smul,Real.norm_of_nonneg ht,hu,mul_one,hb] at hh
  rw [spread,hh,one_smul,smul_zero,add_zero] at he
  exact h _ he

lemma linear_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {a : E m → D →L[ℝ] F}
    (h : ∀ z, ContDiff ℝ ∞ (fun x => a x z)) : ContDiff ℝ ∞ a := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  exact fun v => (h v).contDiffAt.contDiffWithinAt

open Polar in
theorem split_axis (hn : m + 1 < n + 1) {v : Sphere m → E (n+1)}
    (hv : Smooth v) (hnz : ∀ x, v x ≠ 0) :
    ∃ Q : E (m+1) → E (n+1) ≃L[ℝ] (E n × ℝ),
      ContDiff ℝ ∞ (fun x => (Q x).toContinuousLinearMap) ∧
      ContDiff ℝ ∞ (fun x => (Q x).symm.toContinuousLinearMap) ∧
      ∀ x : Sphere m, Q x.val (v x) = (0,‖v x‖) := by
  obtain ⟨a,ha,hne⟩ := missing_unit hn hv
  let u (x : Sphere m) := normalize (v x)
  have hu : Smooth u := fun x => (normalize_smooth (hnz x)).contMDiffAt.comp x (hv x)
  have hm := spread_ne (a := u) (fun x => normalize_unit (hnz x)) ha hne
  let R (z : E (m+1)) := swap (spread u 0 z) a
  let T := (swap a (axis n)).trans (stack n).symm
  have hR : ContDiff ℝ ∞ (fun z => (R z).toContinuousLinearMap) := by
    apply linear_smooth
    intro w
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (swap_smooth (hm z) w).comp z (spread_smooth hu 0).contDiffAt
  refine ⟨fun z => (R z).trans T,?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun z => T.toContinuousLinearMap.comp (R z).toContinuousLinearMap)
    exact (contDiff_const (c := T.toContinuousLinearMap)).clm_comp hR
  · have hi : ContDiff ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) := by
      simpa only [R,swap_involutive] using hR
    change ContDiff ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap.comp T.symm.toContinuousLinearMap)
    exact hi.clm_comp (contDiff_const (c := T.symm.toContinuousLinearMap))
  · intro x
    have he : R x.val (u x) = a := by
      unfold R
      rw [spread_val]
      exact swap_apply ((normalize_unit (hnz x)).trans ha.symm)
    have ht : T a = (0,1) := by
      change (stack n).symm (swap a (axis n) a) = _
      rw [swap_apply (ha.trans (axis_unit n).symm),axis,(stack n).symm_apply_apply]
    have hv' : v x = ‖v x‖ • u x :=
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hnz x)) _).symm
    change T (R x.val (v x)) = _
    calc
      _ = T (R x.val (‖v x‖ • u x)) := congrArg (fun z => T (R x.val z)) hv'
      _ = _ := by rw [map_smul,he,map_smul,ht,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]

end TwoLink.External.FrameTube.Disk
