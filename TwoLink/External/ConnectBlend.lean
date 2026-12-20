module

public import TwoLink.External.ConnectColumn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Splicing arc charts at a point of matching first derivatives

The derivative of a convex blend on the common axis is a convex
blend of derivatives. A ball of invertible operators around the
common derivative therefore allows a smooth transition in a short
interval, with no restriction on the derivative of the cutoff.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff
open Set Function Metric Filter

def Good (F : Box → E 5) (g : ℝ → E 5) (t : ℝ) : Prop :=
  ContDiffAt ℝ ∞ F (t,0) ∧ F (t,0) = g t ∧ Injective (fderiv ℝ F (t,0))

variable {K : Set ℝ} {F G : Box → E 5} {g : ℝ → E 5} {t : ℝ}

lemma Good.congr (h : Good F g t) (he : G =ᶠ[𝓝 ((t,0) : Box)] F) : Good G g t := by
  refine ⟨h.1.congr_of_eventuallyEq he,he.self_of_nhds.trans h.2.1,?_⟩
  rw [he.fderiv_eq]
  exact h.2.2

lemma box_invertible {A : Box →L[ℝ] E 5} (ha : Injective A) : A.IsInvertible := by
  have hd : Module.finrank ℝ Box = Module.finrank ℝ (E 5) := by
    simp [Box,Cross,E,Module.finrank_prod]
  exact Sard.invertible_of_surjective hd
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hd).mp ha)

lemma blend_near (ha : Good F g t) (hb : Good G g t)
    (he : fderiv ℝ F (t,0) = fderiv ℝ G (t,0)) :
    ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (0:ℝ) 1,
      Injective (fderiv ℝ F (s,0) + u • (fderiv ℝ G (s,0) - fderiv ℝ F (s,0))) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (box_invertible ha.2.2).eventually_nhds
  have hc : ContinuousAt (fun s : ℝ => (s,(0:Cross))) t := by fun_prop
  have h₁ := (ha.1.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hc.tendsto
  have h₂ := (hb.1.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hc.tendsto
  rw [← he] at h₂
  filter_upwards [h₁.eventually (ball_mem_nhds _ hr),h₂.eventually (ball_mem_nhds _ hr)]
    with s hs hs' u h
  have hh := (convex_ball _ _).lineMap_mem hs hs' h
  rw [AffineMap.lineMap_apply_module',add_comm] at hh
  exact (hu hh).injective

def blend (F G : Box → E 5) (θ : ℝ → ℝ) (z : Box) :=
  F z + θ z.1 • (G z - F z)

lemma blend_good (ha : Good F g t) (hb : Good G g t) {θ : ℝ → ℝ} (hθ : ContDiffAt ℝ ∞ θ t)
    (hi : Injective (fderiv ℝ F (t,0) + θ t • (fderiv ℝ G (t,0) - fderiv ℝ F (t,0)))) :
    Good (blend F G θ) g t := by
  have hs := hθ.comp (t,(0:Cross)) contDiffAt_fst
  refine ⟨ha.1.add (hs.smul (hb.1.sub ha.1)),?_,?_⟩
  · simp [blend,ha.2.1,hb.2.1]
  have h₁ := (ha.1.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hb.1.differentiableAt (by simp)).hasFDerivAt
  have h := (h₁.fun_add ((hs.differentiableAt (by simp)).hasFDerivAt.fun_smul
    (h₂.fun_sub h₁))).fderiv
  unfold blend
  simp only [Function.comp_apply] at h
  rw [h,ha.2.1,hb.2.1,sub_self,ContinuousLinearMap.smulRight_zero,add_zero]
  exact hi

theorem splice {a b : ℝ} (ht : t ∈ K) (ha : a < t) (hb : t < b)
    (hf : ∀ s ∈ K, s < b → Good F g s)
    (hg : ∀ s ∈ K, a < s → Good G g s)
    (he : fderiv ℝ F (t,0) = fderiv ℝ G (t,0)) :
    ∃ H : Box → E 5, (∀ s ∈ K, Good H g s) ∧
      (∀ z : Box, z.1 ≤ a → H z = F z) ∧ (∀ z : Box, b ≤ z.1 → H z = G z) ∧
      ∀ z, ContDiffAt ℝ ∞ F z → ContDiffAt ℝ ∞ G z → ContDiffAt ℝ ∞ H z := by
  have hh := blend_near (hf t ht hb) (hg t ht ha) he
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (hh.and (isOpen_Ioo.eventually_mem (show t ∈ Ioo a b from ⟨ha,hb⟩)))
  have hl : t-r ∈ closedBall t r := by rw [mem_closedBall,Real.dist_eq];simp [abs_of_pos hr]
  have hk : t+r ∈ closedBall t r := by rw [mem_closedBall,Real.dist_eq];simp [abs_of_pos hr]
  have h₁ : a < t-r := (hu hl).2.1
  have h₂ : t+r < b := (hu hk).2.2
  let θ (s : ℝ) := Real.smoothTransition ((s-(t-r))/(2*r))
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hp : 0 < 2*r := by positivity
  have hF (z : Box) (hz : z.1 ≤ t-r) : blend F G θ z = F z := by
    have hz' : θ z.1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hp.le)
    simp [blend,hz']
  have hG (z : Box) (hz : t+r ≤ z.1) : blend F G θ z = G z := by
    have hz' : θ z.1 = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hp).mpr (by linarith))
    simp [blend,hz']
  refine ⟨blend F G θ,?_,fun z h => hF z (h.trans h₁.le),fun z h => hG z (h₂.le.trans h),
    fun z hl hr => hl.add ((hθ.contDiffAt.comp z contDiffAt_fst).smul (hr.sub hl))⟩
  intro s hs
  rcases lt_or_ge s (t-r) with h | h
  · apply (hf s hs (by linarith)).congr
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with z hz
    exact hF z (le_of_lt hz)
  rcases lt_or_ge (t+r) s with h' | h'
  · apply (hg s hs (by linarith)).congr
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h')] with z hz
    exact hG z (le_of_lt hz)
  have hm : s ∈ closedBall t r := by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith
  exact blend_good (hf s hs (hu hm).2.2) (hg s hs (hu hm).2.1) hθ.contDiffAt
    ((hu hm).1 _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)

end TwoLink.External.Meridian.Connect
