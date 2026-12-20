module

public import TwoLink.External.MorseCancelDirection

/-!
# Spherical cutoffs with a decreasing meridian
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

variable {n : ℕ} {p q : Sphere n}

def latitude (p q : Sphere n) := axial p q.val

lemma meridian (h : q ≠ p) (h' : q ≠ opposite p) :
    ∃ c : ℝ → Sphere n, c 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) ∞ c 0 ∧
      ∃ s < 0, HasDerivAt (latitude p ∘ c) s 0 := by
  let v : ℝ → E (n+1) := fun t => q.val-t • p.val
  have hv : v 0 = q.val := by simp [v]
  have hn : ‖v 0‖ = 1 := by rw [hv,norm_eq_of_mem_sphere q]
  have hs : ContDiffAt ℝ ∞ v 0 := by unfold v; fun_prop
  have hz : v 0 ≠ 0 := hv.symm ▸ sphere_ne q
  refine ⟨unit ∘ v,by rw [comp_apply,hv,unit_val_eq],
    (unit_smooth hz).comp _ hs.contMDiffAt,latitude p q ^ 2 - 1,?_,?_⟩
  · have ha : -1 < latitude p q := (pole_bound p q).1.lt_of_ne
      (fun he => h' (pole_min p q he.symm))
    have hb : latitude p q < 1 := (pole_bound p q).2.lt_of_ne
      (fun he => h (pole_max p q he))
    nlinarith
  have hd : HasDerivAt v (-p.val) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const p.val).const_sub q.val
  have ht : HasDerivAt (fun t => ‖v t‖) (-latitude p q) 0 := by
    have ht := hd.norm_sq.sqrt (by rw [hn]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _),hv,inner_neg_right] at ht
    convert! ht using 1
    rw [latitude,axial]
    norm_num
    ring
  have hl : HasDerivAt (fun t => axial p (v t)) (-1) 0 := by
    simpa only [axial,inner_zero_right,zero_add,inner_neg_left,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere p,one_pow] using hd.inner ℝ (hasDerivAt_const 0 p.val)
  have hh := hl.div ht (by rw [hn]; norm_num)
  have he : latitude p ∘ unit ∘ v =ᶠ[𝓝 0] fun t => axial p (v t) / ‖v t‖ := by
    filter_upwards [hs.continuousAt.eventually (eventually_ne_nhds hz)] with t ht
    rw [comp_apply,comp_apply,latitude,unit_val ht,axial_smul,div_eq_inv_mul]
  rw [he.hasDerivAt_iff]
  convert! hh using 1
  rw [hn,hv,latitude]
  ring

structure Angular (p : Sphere n) (g : Sphere n → ℝ) : Prop where
  smooth : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ g
  bound : ∀ q, g q ∈ Icc 0 1
  center : g p = 1
  facing : ∀ q, 0 < g q → 0 < latitude p q
  move : ∀ q, q ≠ p → 0 < g q → ∃ c : ℝ → Sphere n, c 0 = q ∧
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) ∞ c 0 ∧
    (∃ s < 0, HasDerivAt (latitude p ∘ c) s 0) ∧
    ∃ s ≤ 0, HasDerivAt (g ∘ c) s 0

namespace Angular

variable {g : Sphere n → ℝ} (H : Angular p g)

include H in
lemma move_all (h : q ≠ p) (h' : q ≠ opposite p) :
    ∃ c : ℝ → Sphere n, c 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) ∞ c 0 ∧
      (∃ s < 0, HasDerivAt (latitude p ∘ c) s 0) ∧ ∃ s ≤ 0, HasDerivAt (g ∘ c) s 0 := by
  rcases (H.bound q).1.eq_or_lt with ht|ht
  · obtain ⟨c,hc,hs,hd⟩ := meridian h h'
    have hm : IsLocalMin (g ∘ c) 0 := by
      filter_upwards with t
      simpa only [comp_apply,hc,← ht] using (H.bound (c t)).1
    have hd' := (((H.smooth _).comp _ hs).contDiffAt.differentiableAt (by simp)).hasDerivAt
    exact ⟨c,hc,hs,hd,_,(hm.hasDerivAt_eq_zero hd').le,hd'⟩
  exact H.move q h ht

end Angular
end TwoLink.External.Morse.Cancellation
