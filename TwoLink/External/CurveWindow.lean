module

public import TwoLink.External.CurveGraph
public import TwoLink.External.CurveTwist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A wide annular coordinate over the chosen interval of a circle

The coordinate ranges over a full turn with one point removed. The
removed point is in the complementary interval. Near the two ends of
the ribbon we narrow the coordinate by a factor k.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

def spread (u : ℝ) := arctan u / π

@[simp] lemma spread_zero : spread 0 = 0 := by simp [spread]

attribute [local fun_prop] Real.contDiff_arctan

lemma spread_smooth : ContDiff ℝ ∞ spread := by unfold spread;fun_prop

lemma spread_pos (u : ℝ) : 0 < deriv spread u := by
  rw [show deriv spread u = 1/(1+u^2)/π from ((hasDerivAt_arctan u).div_const π).deriv]
  positivity

lemma spread_strict : StrictMono spread :=
  fun _ _ h => div_lt_div_of_pos_right (arctan_strictMono h) pi_pos

lemma spread_bound (u : ℝ) : |spread u| < 1/2 := by
  rw [spread,abs_div,abs_of_pos pi_pos,div_lt_iff₀ pi_pos,abs_lt]
  constructor <;> linarith [neg_pi_div_two_lt_arctan u,arctan_lt_pi_div_two u]

lemma spread_surj {r : ℝ} (hr : |r| < 1/2) : ∃ u, spread u = r := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  have h₃ := mul_lt_mul_of_pos_right h₁ pi_pos
  have h₄ := mul_lt_mul_of_pos_right h₂ pi_pos
  exact ⟨tan (r*π),by rw [spread,arctan_tan (by linarith) (by linarith),mul_div_cancel_right₀ _ pi_ne_zero]⟩

structure Window where
  d : ℝ
  m : ℝ
  lo : 0 < m
  hi : m < d
  front : m < 1/2
  back : d - m < 1/2

namespace Window

variable (W : Window) {k p : ℝ}

lemma pos : 0 < W.d := W.lo.trans W.hi
lemma short : W.d < 1 := by linarith [W.front,W.back]

def center (p : ℝ) :=
  W.m - W.m * smoothTransition (-p) + (W.d-W.m) * smoothTransition p

def width (k p : ℝ) := 1 - (1-k) * (smoothTransition (-p) + smoothTransition p)

def angle (k p u : ℝ) := W.center p + width k p * spread u

lemma width_bound (hk : k ∈ Ioc (0:ℝ) 1) (p : ℝ) : width k p ∈ Ioc 0 1 := by
  have hl := hk.1
  have hr := hk.2
  have he : smoothTransition (-p) + smoothTransition p ≤ 1 := by
    rcases le_total 0 p with h|h
    · rw [smoothTransition.zero_of_nonpos (by linarith),zero_add]
      exact smoothTransition.le_one _
    · rw [smoothTransition.zero_of_nonpos h,add_zero]
      exact smoothTransition.le_one _
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hr) he
  have h₂ := mul_nonneg (sub_nonneg.mpr hr)
    (add_nonneg (smoothTransition.nonneg (-p)) (smoothTransition.nonneg p))
  unfold width
  constructor <;> linarith

lemma angle_bound (hk : k ∈ Ioc (0:ℝ) 1) (p u : ℝ) :
    |W.angle k p u - W.center p| < 1/2 := by
  have h := width_bound hk p
  rw [angle,add_sub_cancel_left,abs_mul,abs_of_pos h.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans_lt (spread_bound u)

lemma angle_inj (hk : k ∈ Ioc (0:ℝ) 1) (p : ℝ) (b : Sphere 1) :
    Injective (fun u => rotate (W.angle k p u) b) := by
  intro u v h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (W.angle_bound hk p u)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (W.angle_bound hk p v)
  have he := rotate_inj (r := W.angle k p u) (s := W.angle k p v)
    (by linarith) (by linarith) h
  exact spread_strict.injective (mul_left_cancel₀ (width_bound hk p).1.ne' (add_left_cancel he))

lemma angle_left (hp : p ≤ -1) (k u : ℝ) : W.angle k p u = k * spread u := by
  unfold angle center width
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ -p),
    smoothTransition.zero_of_nonpos (by linarith : p ≤ 0)]
  ring

lemma angle_right (hp : 1 ≤ p) (k u : ℝ) : W.angle k p u = W.d + k * spread u := by
  unfold angle center width
  rw [smoothTransition.zero_of_nonpos (by linarith : -p ≤ 0),
    smoothTransition.one_of_one_le hp]
  ring

@[simp] lemma angle_mid (k u : ℝ) : W.angle k 0 u = W.m + spread u := by
  simp [angle,center,width,smoothTransition.zero]

@[simp] lemma angle_core (k p : ℝ) : W.angle k p 0 = W.center p := by simp [angle]

lemma angle_smooth (k e : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => W.angle k (z.1/e) z.2) := by
  unfold angle center width spread
  fun_prop

lemma angle_local (hk : k ∈ Ioc (0:ℝ) 1) (e : ℝ) :
    IsLocalDiffeomorph plane plane ∞ (graph (fun z => W.angle k (z.1/e) z.2)) := by
  intro z
  apply graph_local (Eventually.of_forall (fun p => (W.angle_smooth k e).contDiffAt (x := p)))
  change deriv (fun r => W.center (z.1/e) + width k (z.1/e) * spread r) z.2 ≠ 0
  rw [deriv_const_add,deriv_const_mul _ (spread_smooth.differentiable (by simp) _)]
  exact mul_ne_zero (width_bound hk _).1.ne' (spread_pos _).ne'


def flow (r : ℝ) := smoothTransition (r/W.d)

def profile (u : ℝ) := -W.flow (W.m + spread u)

lemma flow_before {r : ℝ} (h : r ≤ 0) : W.flow r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h W.pos.le)

lemma flow_after {r : ℝ} (h : W.d ≤ r) : W.flow r = 1 :=
  smoothTransition.one_of_one_le ((one_le_div W.pos).mpr h)

lemma flow_smooth : ContDiff ℝ ∞ W.flow := by unfold flow;fun_prop

lemma flow_range (r : ℝ) : W.flow r ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma cover {r : ℝ} (h : r ∈ Icc 0 W.d) : ∃ u, W.m + spread u = r := by
  obtain ⟨u,hu⟩ := spread_surj (r := r-W.m) (by
    rw [abs_lt];constructor <;> linarith [h.1,h.2,W.front,W.back])
  exact ⟨u,by rw [hu,add_sub_cancel]⟩

lemma valid : Profile (-1) W.profile := by
  refine ⟨Or.inr rfl,by unfold profile flow spread;fun_prop,?_⟩
  obtain ⟨l,hl⟩ := W.cover (left_mem_Icc.mpr W.pos.le)
  obtain ⟨r,hr⟩ := W.cover (right_mem_Icc.mpr W.pos.le)
  have h : W.m + spread l < W.m + spread r := hl.trans_lt (W.pos.trans_eq hr.symm)
  refine ⟨l,r,spread_strict.lt_iff_lt.mp (lt_of_add_lt_add_left h),?_,?_⟩
  · intro t ht
    rw [profile,W.flow_before ((add_le_add_right (spread_strict.monotone ht) W.m).trans_eq hl),
      neg_zero]
  · intro t ht
    rw [profile,W.flow_after (hr.symm.trans_le (add_le_add_right (spread_strict.monotone ht) W.m))]

end Window
end TwoLink.External.Curve
