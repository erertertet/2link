module

public import TwoLink.External.FibreLift

/-!
# Smooth right inverses on the new belt patch

At an equatorial point the normal parameter is a coordinate of a
unit vector. Holding its original equatorial direction fixed gives
a local section. This formula also works on the new core.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Filter Set Function Manifold Ambient Topology Metric SurgerySpace
open scoped Manifold Topology ContDiff

namespace NormalShift

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [TopologicalSpace Z]
    {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    [ChartedSpace H Z] {I : ModelWithCorners ℝ D H} {e : Z → X} {z : Z}
    {g : X → E 2} {f : Z → E 2}

theorem regular_chart (he : IsLocalDiffeomorphAt I (𝓡 5) ∞ e z)
    (h : g ∘ e =ᶠ[𝓝 z] f) (hs : ∀ᶠ y in 𝓝 z, ContMDiffAt I (𝓡 2) ∞ f y)
    (s : E 2 → Z) (h₀ : s 0 = z) (hd : ContMDiffAt (𝓡 2) I ∞ s 0)
    (hi : ∀ᶠ v in 𝓝 (0:E 2), f (s v) = v) : Regular g (e z) := by
  have ht : Tendsto he.localInverse (𝓝 (e z)) (𝓝 z) := by
    simpa only [he.localInverse_left_inv he.localInverse_mem_target] using
      he.continuousAt_localInverse.tendsto
  have hv : Tendsto s (𝓝 0) (𝓝 z) := h₀ ▸ hd.continuousAt.tendsto
  have hg : g =ᶠ[𝓝 (e z)] f ∘ he.localInverse := by
    filter_upwards [he.localInverse_eventuallyEq_right,ht.eventually h] with y hy hy'
    exact (congrArg g hy.symm).trans hy'
  refine ⟨?_,e ∘ s,congrArg e h₀,
    (show ContMDiffAt I (𝓡 5) ∞ e (s 0) by rw [h₀];exact he.contMDiffAt).comp _ hd,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hg,ht.eventually hs,
      he.localInverse_open_source.mem_nhds he.localInverse_mem_source] with y hy hy' hy''
    exact (hy'.comp y (he.contMDiffOn_localInverse.contMDiffAt
      (he.localInverse_open_source.mem_nhds hy''))).congr_of_eventuallyEq hy
  filter_upwards [hv.eventually h,hi] with v hv₁ hv₂
  exact hv₁.trans hv₂

end NormalShift

namespace PlanePair

open Meridian.Trace.State

def latitude (y : Sphere 1) (w : E 2) : E 4 :=
  pack (Real.sqrt (1-‖w‖^2) • y.val,w)

lemma latitude_zero (y : Sphere 1) : latitude y 0 = axis y.val := by
  simp only [latitude,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sub_zero,Real.sqrt_one,one_smul]
  rfl

lemma latitude_norm (y : Sphere 1) {w : E 2} (hw : ‖w‖ < 1) : ‖latitude y w‖ = 1 := by
  have hp : 0 ≤ 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hn : ‖latitude y w‖^2 = 1 := by
    rw [latitude,pack_norm,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hp,sub_add_cancel]
  nlinarith [norm_nonneg (latitude y w)]

lemma latitude_smooth (y : Sphere 1) : ContDiffAt ℝ ∞ (latitude y) 0 := by
  have h : ContDiffAt ℝ ∞ (fun w : E 2 => Real.sqrt (1-‖w‖^2)) 0 :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by simp)
  exact pack.contDiff.contDiffAt.comp _ ((h.smul contDiffAt_const).prodMk contDiffAt_id)

lemma latitude_normal (y : Sphere 1) {w : E 2} (hw : ‖w‖ < 1) :
    normal (unit (latitude y w)).val = w := by
  have hn := latitude_norm y hw
  rw [unit_val (norm_ne_zero_iff.mp (by rw [hn];simp)),hn,inv_one,one_smul,latitude,snd]

def beltCoord (r : ℝ) (z : Patch 3 1) := squeeze r (beltRadius z.2 • normal z.1.val)

lemma belt_smooth_coord (r : ℝ) : ContMDiff (Model 3 1) (𝓡 2) ∞ (beltCoord r) := by
  have : Fact (Module.finrank ℝ (E (3+1)) = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ContMDiff (Model 3 1) (𝓡 2) ∞
      (fun z : Patch 3 1 => normal z.1.val) :=
    normal.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)
  exact (squeeze_smooth r).contMDiff.comp
    (((belt_smooth 2).contMDiff.comp contMDiff_snd).smul hd)

lemma belt_coord_zero (r : ℝ) (q : Patch 1 1) : beltCoord r (band q) = 0 := by
  change squeeze r (beltRadius q.2 • normal (axis q.1.val)) = 0
  rw [axis_snd,smul_zero,squeeze_zero]

theorem belt_section {r : ℝ} (hr : 0 < r) (q : Patch 1 1) :
    ∃ s : E 2 → Patch 3 1, s 0 = band q ∧ ContMDiffAt (𝓡 2) (Model 3 1) ∞ s 0 ∧
      ∀ᶠ v in 𝓝 (0:E 2), beltCoord r (s v) = v := by
  let w (v : E 2) := (beltRadius q.2)⁻¹ • (squeeze r).symm v
  have h₀ : w 0 = 0 := by
    rw [show w 0 = (beltRadius q.2)⁻¹ • (squeeze r).symm 0 from rfl,
      squeeze,OpenPartialHomeomorph.univBall_symm_apply_center,smul_zero]
  have hd : ContDiffAt ℝ ∞ w 0 :=
    (contDiffAt_const (c := (beltRadius q.2)⁻¹)).smul (squeeze_inverse (mem_ball_self hr))
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [h₀] using hd.continuousAt.tendsto
  let s (v : E 2) : Patch 3 1 := (unit (latitude q.1 (w v)),q.2)
  have he : latitude q.1 (w 0) = axis q.1.val := by rw [h₀,latitude_zero]
  have hn : latitude q.1 (w 0) ≠ 0 := by rw [he,axis_ne,← norm_ne_zero_iff,norm_eq_of_mem_sphere];simp
  refine ⟨s,Prod.ext ?_ rfl,?_,?_⟩
  · change unit (latitude q.1 (w 0)) = equator q.1
    rw [he,axis_unit (axis_ne.mp (he ▸ hn))]
    congr 1
    simpa using unit_smul q.1 (by norm_num : (0:ℝ) < 1)
  · have h : ContDiffAt ℝ ∞ (latitude q.1) (w 0) := h₀.symm ▸ latitude_smooth q.1
    exact ((unit_smooth hn).comp 0 (f := latitude q.1 ∘ w)
      (h.comp 0 hd).contMDiffAt).prodMk contMDiffAt_const
  filter_upwards [ht (ball_mem_nhds (0:E 2) zero_lt_one),ball_mem_nhds (0:E 2) hr] with v hv hv'
  change squeeze r (beltRadius q.2 • normal (unit (latitude q.1 (w v))).val) = v
  rw [latitude_normal q.1 (mem_ball_zero_iff.mp hv)]
  exact (congrArg (squeeze r) (smul_inv_smul₀ (belt_pos q.2).ne' ((squeeze r).symm v))).trans
    ((squeeze r).right_inv (by rw [squeeze,OpenPartialHomeomorph.univBall_target _ hr];exact hv'))

end PlanePair

end TwoLink.External
