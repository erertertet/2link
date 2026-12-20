module

public import TwoLink.External.MorseSquare
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The smooth quadratic remainder at a critical point

The integral of the Hessian along a segment, with weight one minus
the segment parameter, is a smooth family of bilinear forms. Its
diagonal equals the increment of the function.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Taylor

open scoped ContDiff Topology
open Function Set Filter Metric MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {a x : V} {t : ℝ}

def hessian (f : V → ℝ) := fderiv ℝ (fderiv ℝ f)

def weight (f : V → ℝ) (a x : V) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (1-t) • hessian f (a + t • x)

def remainder (f : V → ℝ) (a x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ∫ t in Icc (0:ℝ) 1, weight f a x t

lemma hessian_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (hessian f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)

lemma smooth_weight {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A × ℝ → B} {x : A}
    (h : ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun q : A × ℝ => (1-q.2) • f q) (x,t) :=
  ((contDiffAt_const (c := (1:ℝ))).sub contDiffAt_snd).smul h

lemma weight_smooth (hf : ContDiffAt ℝ ∞ f (a + t • x)) :
    ContDiffAt ℝ ∞ (uncurry (weight f a)) (x,t) :=
  smooth_weight (f := fun q : V × ℝ => hessian f (a + q.2 • q.1))
    ((hessian_smooth hf).comp (x,t) (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_fst)))

lemma interval : ∫ t in Icc (0:ℝ) 1, 1-t = (1/2:ℝ) := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => y - (1/2:ℝ) * (y*y)) (1-t) t := by
    have h := hasDerivAt_id' t
    simpa only [one_mul,mul_one,show (1/2:ℝ) * (t+t) = t by ring] using
      h.fun_sub ((h.fun_mul h).const_mul (1/2:ℝ))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  norm_num

lemma integral_weight [FiniteDimensional ℝ V] (v : V) :
    (∫ t in Icc (0:ℝ) 1, (1-t) • v) = (1/2:ℝ) • v := by
  rw [integral_smul_const,interval]

lemma remainder_zero [FiniteDimensional ℝ V] (f : V → ℝ) (a : V) :
    remainder f a 0 = (1/2 : ℝ) • hessian f a := by
  simp only [remainder,weight,smul_zero,add_zero]
  exact integral_weight _

set_option maxHeartbeats 500000 in
lemma segment_deriv (hf : ContDiffAt ℝ ∞ f (a + t • x)) :
    HasDerivAt (fun s : ℝ => f (a + s • x) + (1-s) * fderiv ℝ f (a + s • x) x)
      (weight f a x t x x) t := by
  have hs : HasDerivAt (fun s : ℝ => a + s • x) x t := by
    simpa using ((hasDerivAt_id' t).smul_const x).const_add a
  have hg := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hs
  have hD := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hD.comp_hasDerivAt t hs).clm_apply (hasDerivAt_const t x)
  have h := hg.fun_add (((hasDerivAt_id' t).const_sub 1).fun_mul hh)
  change HasDerivAt _ ((1-t) * hessian f (a + t • x) x x) t
  simpa only [comp_apply,map_zero,add_zero,neg_mul,one_mul,← add_assoc,add_neg_cancel,zero_add,
    hessian] using h

end TwoLink.External.Morse.Taylor
