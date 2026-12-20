module

public import TwoLink.External.MorseCancelAngular
public import TwoLink.External.MorseCancelLocal

/-!
# Replacing a minimum by an affine height near its center

In polar coordinates we interpolate in each radial segment, leaving
a spherical cutoff as the weight of the affine height at the outer end.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold

namespace Window

variable {α d b v : ℝ} (W : Window (α-d) (α+d) b v) {n : ℕ}
  (J : Ramp α (α+d)) {p q : Sphere n} {g : Sphere n → ℝ} {r : ℝ}

def baseWeight (g : Sphere n → ℝ) (r : ℝ) (q : Sphere n) :=
  mix (J.w (α+r^2)) 1 (g q)

def under (p : Sphere n) (g : Sphere n → ℝ) (x : E (n+1)) :=
  mix (baseWeight J g ‖x‖ (unit x)) (W.profile (α+‖x‖^2)) (W.lowAxis (axial p x))

lemma weight_bound (H : Angular p g) (r : ℝ) (q : Sphere n) :
    baseWeight J g r q ∈ Icc 0 1 :=
  mix_range (J.bound _) ⟨zero_le_one,le_rfl⟩ (H.bound _)

lemma under_near (p : Sphere n) (g : Sphere n → ℝ) :
    W.under J p g =ᶠ[𝓝 0] W.lowAxis ∘ axial p := by
  have hs : Tendsto (fun x : E (n+1) => α+‖x‖^2) (𝓝 0) (𝓝 α) := by
    have hc : ContinuousAt (fun x : E (n+1) => α+‖x‖^2) 0 := by fun_prop
    simpa using hc.tendsto
  filter_upwards [hs.eventually (J.left _ le_rfl)] with x hx
  rw [under,baseWeight,hx,mix_left,mix_right,comp_apply]

lemma under_smooth (H : Angular p g) : ContDiff ℝ ∞ (W.under J p g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    exact (W.low_smooth.comp (axial_smooth p)).contDiffAt.congr_of_eventuallyEq
      (W.under_near J p g)
  have hs : ContDiffAt ℝ ∞ (fun y : E (n+1) => α+‖y‖^2) x :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).contDiffAt
  have hg := (H.smooth _).comp x (unit_smooth h)
  have hm := mix_smooth (J.smooth.contDiffAt.contMDiffAt.comp x hs.contMDiffAt)
    (contMDiffAt_const (c := (1:ℝ))) hg
  exact (mix_smooth hm (W.profile_smooth.contDiffAt.contMDiffAt.comp x hs.contMDiffAt)
    (W.low_smooth.comp (axial_smooth p)).contDiffAt.contMDiffAt).contDiffAt

include W in
lemma base_interval (h : r^2 ≤ d) : α+r^2 ∈ Icc (α-d) b := by
  constructor <;> linarith [W.ab,sq_nonneg r]

include W in
lemma base_bound_sq (q p : Sphere n) (h : r^2 ≤ d) : (r*latitude p q)^2 ≤ 4*(v-(α-d)) := by
  have hs : (latitude p q)^2 ≤ 1 := by
    have hh := axial_sq p q.val
    rw [norm_eq_of_mem_sphere,one_pow] at hh
    exact hh
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r),W.ab,W.bv,sq_nonneg r]

lemma base_compare (q p : Sphere n) (h : r^2 ≤ d) :
    W.lowAxis (r*latitude p q) ≤ W.profile (α+r^2) := by
  linarith [(W.low_bound (W.base_bound_sq q p h)).2,
    (W.profile_bound (W.base_interval h)).1,W.pos]

lemma under_range (H : Angular p g) {x : E (n+1)} (hx : ‖x‖^2 ≤ d) :
    W.under J p g x ∈ Icc (α-d) v := by
  have ht := W.profile_range (W.base_interval hx)
  have hs := W.low_range (show (axial p x)^2 ≤ 4*(v-(α-d)) by
    linarith [axial_sq p x,W.ab,W.bv,sq_nonneg ‖x‖])
  have hh := mix_range (weight_bound J H ‖x‖ (unit x)) ht hs
  exact ⟨W.ua.le.trans hh.1,hh.2.trans W.bv.le⟩

lemma under_polar (p q : Sphere n) (g : Sphere n → ℝ) (hr : 0 < r) :
    W.under J p g (r • q.val) =
     mix (baseWeight J g r q) (W.profile (α+r^2)) (W.lowAxis (r*latitude p q)) := by
  rw [under,norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere q,mul_one,
    unit_smul q hr,axial_smul,latitude]

lemma under_center (p : Sphere n) (g : Sphere n → ℝ) :
    AxisSlope (W.under J p g) 0 := by
  let l : ℝ → E (n+1) := fun t => t • p.val
  have hs : ContDiffAt ℝ ∞ l 0 := by unfold l; fun_prop
  have h0 : l 0 = 0 := zero_smul _ _
  refine ⟨l,h0,hs,-W.k,(neg_neg_of_pos W.k_pos).ne,(W.low_deriv 0).congr_of_eventuallyEq ?_⟩
  have he : Tendsto l (𝓝 0) (𝓝 0) := h0 ▸ hs.continuousAt.tendsto
  filter_upwards [he.eventually (W.under_near J p g)] with t ht
  rw [comp_apply,ht,comp_apply]
  simp [l,axial_smul,axial_self]

end Window
end TwoLink.External.Morse.Cancellation
