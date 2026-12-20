module

public import TwoLink.External.ConnectGeneric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smoothing a continuous arc with fixed ends

Approximate on the whole compact interval, then use the same
cutoff both for pasting and for the two perturbations into
general position. This leaves entire neighborhoods of the
eventual attachment points fixed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff Manifold
open Set Function Filter Metric Manifold

lemma approximate {f : ℝ → E 5} {K : Set ℝ} (hc : IsClosed K)
    (hf : ∀ x ∈ K, ContinuousAt f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → E 5, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < δ := by
  classical
  let t (x : ℝ) := if x ∈ K then ball (f x) δ else univ
  have ht (x : ℝ) : Convex ℝ (t x) := by
    unfold t
    split
    · exact convex_ball _ _
    · exact convex_univ
  have hl (x : ℝ) : ∃ c : E 5, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x,?_⟩
    by_cases hx : x ∈ K
    · filter_upwards [(hf x hx).eventually (ball_mem_nhds _ hδ)] with y hy
      unfold t
      split
      · exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)
      exact mem_univ _
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
      unfold t
      rw [ite_eq_right hy]
      exact mem_univ _
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ,ℝ)
    (n := ⊤) ht hl
  refine ⟨g,(contMDiff_iff_contDiff.mp g.contMDiff).of_le (by simp),fun x hx => ?_⟩
  simpa [t,hx,mem_ball,dist_eq_norm] using hg x

def interval := Icc (-3/2 : ℝ) (3/2)
def middle := Icc (-7/8 : ℝ) (7/8)

lemma middle_sub : middle ⊆ interval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

lemma interval_abs {x : ℝ} (hx : x ∈ interval) : |x| ≤ 3/2 :=
  abs_le.mpr ⟨by linarith [hx.1],hx.2⟩

private def cutoff (x : ℝ) := Real.smoothTransition (16 * (1/2 - x^2))

private lemma cutoff_smooth (x : ℝ) : ContDiffAt ℝ ∞ cutoff x :=
  Real.smoothTransition.contDiffAt.comp x (by fun_prop)

private lemma outer {x : ℝ} (hx : cutoff x = 0) : 1/2 < |x| := by
  unfold cutoff at hx
  rw [Real.smoothTransition.zero_iff_nonpos] at hx
  nlinarith [sq_abs x,abs_nonneg x]

private lemma inner {x : ℝ} (hx : |x| ≤ 1/2) : ∀ᶠ t in 𝓝 x, cutoff t = 1 := by
  have he : 1 < 16 * (1/2 - x^2) := by nlinarith [sq_abs x,abs_nonneg x]
  have hc : ContinuousAt (fun t : ℝ => 16 * (1/2 - t^2)) x := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds he)] with t ht
  exact Real.smoothTransition.one_of_one_le (le_of_lt ht)

private lemma fixed {x : ℝ} (hx : 3/4 ≤ |x|) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x]

variable {f : ℝ → E 5}

theorem smooth_arc {ε : ℝ} (hε : 0 < ε) (hc : ∀ x ∈ interval, ContinuousAt f x)
    (hf : ∀ x ∈ interval, 1/2 < |x| → ContDiffAt ℝ ∞ f x)
    (hi : ∀ x ∈ interval, ∀ y ∈ interval, 1/2 < |x| → 1/2 < |y| → f x = f y → x = y)
    (hd : ∀ x ∈ interval, 1/2 < |x| → deriv f x ≠ 0) :
    ∃ g : ℝ → E 5, InjOn g interval ∧ (∀ x ∈ interval, ContDiffAt ℝ ∞ g x) ∧
      (∀ x ∈ interval, deriv g x ≠ 0) ∧ (∀ x, 3/4 ≤ |x| → g x = f x) ∧
      ∀ x ∈ interval, ‖g x - f x‖ < ε := by
  obtain ⟨h,hh,hs⟩ := approximate isClosed_Icc hc (half_pos hε)
  let j (x : ℝ) := f x + cutoff x • (h x - f x)
  have hj (x : ℝ) (hx : x ∈ interval) : ContDiffAt ℝ ∞ j x := by
    rcases lt_or_ge (1/2) |x| with h₁ | h₁
    · exact (hf _ hx h₁).add ((cutoff_smooth x).smul (hh.contDiffAt.sub (hf _ hx h₁)))
    apply hh.contDiffAt.congr_of_eventuallyEq
    filter_upwards [inner h₁] with t ht
    simp [j,ht]
  have hz (x : ℝ) (h₁ : cutoff x = 0) : j x = f x := by simp [j,h₁]
  have hB (x : ℝ) : |cutoff x| ≤ 1 := by
    unfold cutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hC (x : ℝ) (hx : x ∈ interval) : |cutoff x| ≤ 2 ∧ |x * cutoff x| ≤ 2 := by
    rw [abs_mul]
    constructor
    · linarith [hB x]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hB _)).trans (by linarith [interval_abs hx])
  have hij (x : ℝ) (hx : x ∈ interval) (y : ℝ) (hy : y ∈ interval)
      (ha : cutoff x = 0) (hb : cutoff y = 0) (he : j x = j y) : x = y :=
    hi _ hx _ hy (outer ha) (outer hb) ((hz _ ha).symm.trans (he.trans (hz _ hb)))
  have hdj (x : ℝ) (hx : x ∈ interval) (ha : cutoff x = 0) : deriv j x ≠ 0 := by
    have he : deriv cutoff x = 0 :=
      (show IsLocalMin cutoff x from Eventually.of_forall fun y => by
        change cutoff x ≤ cutoff y
        rw [ha]
        exact Real.smoothTransition.nonneg _).deriv_eq_zero
    have h₁ := ((hf x hx (outer ha)).differentiableAt (by simp)).hasDerivAt
    have h₂ := ((cutoff_smooth x).differentiableAt (by simp)).hasDerivAt
    have h₃ := (hh.differentiable (by simp) x).hasDerivAt
    have h₄ : HasDerivAt j (deriv f x) x := by
      simpa [he,ha] using! h₁.add (h₂.smul (h₃.sub h₁))
    rw [h₄.deriv]
    exact hd _ hx (outer ha)
  obtain ⟨g,hg,hg',hg'',he,ha⟩ := generic_arc (half_pos hε) hj (fun x _ => cutoff_smooth x)
    hC hij hdj
  refine ⟨g,hg,hg',hg'',fun x hx => (he x (fixed hx)).trans (hz _ (fixed hx)),fun x hx => ?_⟩
  have hn : ‖j x - f x‖ < ε/2 := by
    unfold j
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB x)).trans_lt (hs x hx)
  have ht := dist_triangle (g x) (j x) (f x)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  linarith [ha x hx]

end TwoLink.External.Meridian.Connect
