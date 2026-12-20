module

public import TwoLink.External.ParamProjective

/-!
# Matching a one-jet on the sphere

Take the differential of the homogeneous lift of the inverse
diffeomorphism. The resulting projective change of coordinates makes
the new homogeneous representative fix a point to first order.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube
open scoped ContDiff Topology Manifold

local instance : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩

variable (h : Param)

def lift (z : E 3) : E 3 := ‖z‖ • (h (angle z)).val

lemma lift_smooth {z : E 3} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (lift h) z := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact ((contDiffAt_norm ℝ hz).contMDiffAt).smul
    ((contMDiff_coe_sphere (E := E (2+1)) (n := 2) _).comp z
      ((h.contMDiff _).comp z (angle_smooth hz)))

lemma lift_norm (z : E 3) : ‖lift h z‖ = ‖z‖ := by simp [lift,norm_smul]

lemma lift_ne {z : E 3} (hz : z ≠ 0) : lift h z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [lift_norm]; exact norm_ne_zero_iff.mpr hz)

lemma lift_angle {z : E 3} (hz : z ≠ 0) : angle (lift h z) = h (angle z) :=
  Uncap.angle_smul _ (norm_pos_iff.mpr hz)

lemma lift_unit (q : Sphere 2) : lift h q.val = (h q).val := by simp [lift]

lemma lift_right : lift h ∘ lift h.symm = id := by
  funext x
  by_cases hx : x = 0
  · simp [hx,lift]
  change ‖lift h.symm x‖ • (h (angle (lift h.symm x))).val = x
  rw [lift_angle _ hx,h.apply_symm_apply,lift_norm]
  exact Uncap.out_polar hx

def diff (q : Sphere 2) := fderiv ℝ (lift h) q.val

lemma diff_inv (q : Sphere 2) : (diff h (h.symm q)).comp (diff h.symm q) = .id ℝ (E 3) := by
  have hd := congrArg (fun f => fderiv ℝ f q.val) (lift_right h)
  rw [fderiv_comp _ ((lift_smooth h (lift_ne _ (sphere_nonzero q))).differentiableAt (by simp))
    ((lift_smooth h.symm (sphere_nonzero q)).differentiableAt (by simp)),lift_unit,
    fderiv_id] at hd
  exact hd

lemma diff_radial (q : Sphere 2) : diff h q q.val = (h q).val := by
  have ht : HasDerivAt (fun t : ℝ => t • q.val) q.val 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const q.val
  have hc := ((lift_smooth h
    (show (1:ℝ) • q.val ≠ 0 by rw [one_smul];exact sphere_nonzero q)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 1 ht
  rw [one_smul] at hc
  have he : HasDerivAt (fun t : ℝ => t • (h q).val) (h q).val 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (h q).val
  apply hc.unique
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t h₀
  simp [lift,Uncap.angle_smul _ h₀,norm_smul,abs_of_pos h₀]

def linear (q : Sphere 2) : Linear := by
  let D := diff h.symm q
  have hi : Injective D := LeftInverse.injective (g := diff h (h.symm q)) fun v =>
    DFunLike.congr_fun (diff_inv h q) v
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  exact ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)

structure Anchored (q : Sphere 2) (k : Param) where
  g : E 3 → E 3
  smooth : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g z
  nz : ∀ z, z ≠ 0 → g z ≠ 0
  sphere : ∀ x : Sphere 2, angle (g x.val) = k x
  fix : g q.val = q.val
  tangent : HasFDerivAt g (.id ℝ (E 3)) q.val

def anchor (q : Sphere 2) : Anchored q ((projective (linear h q)).trans h) where
  g := lift h ∘ linear h q
  smooth _ hz := (lift_smooth h (ne _ hz)).comp _ (linear h q).contDiff.contDiffAt
  nz _ hz := lift_ne h (ne _ hz)
  sphere x := lift_angle h (ne _ (sphere_nonzero x))
  fix := by
    change lift h (diff h.symm q q.val) = _
    rw [diff_radial,lift_unit,h.apply_symm_apply]
  tangent := by
    have he : linear h q q.val = (h.symm q).val := diff_radial h.symm q
    have hh := ((lift_smooth h (ne (linear h q) (sphere_nonzero q))).differentiableAt
      (by simp)).hasFDerivAt.comp q.val (linear h q).hasFDerivAt
    rw [he] at hh
    rw [← diff_inv h q]
    exact hh

end TwoLink.External.Param
