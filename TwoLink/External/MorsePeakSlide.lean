module

public import TwoLink.External.CurveGraph
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactly supported translations of a normal coordinate

A small translation times a bump has strictly positive spatial
derivative after adding the identity. The inverse varies smoothly
with the time parameter by the local graph criterion.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Curve

open scoped Topology ContDiff Manifold
open Function Filter Set Manifold Real

structure Slide (y : ℝ) where
  go : ℝ × ℝ → ℝ
  back : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ go
  reverse : ContDiff ℝ ∞ back
  left : ∀ s t, back (s,go (s,t)) = t
  right : ∀ s t, go (s,back (s,t)) = t
  fixed : ∀ s t, t ∉ Icc (-2) 2 → go (s,t) = t
  start : ∀ t, go (0,t) = t
  finish : ∀ t, |t| ≤ 1 → go (1,t) = t+y

namespace Slide

variable {f b : ℝ × ℝ → ℝ}

lemma back_smooth (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s t, 0 < deriv (fun u => f (s,u)) t)
    (hl : ∀ s t, b (s,f (s,t)) = t) (hr : ∀ s t, f (s,b (s,t)) = t) :
    ContDiff ℝ ∞ b := by
  let G (z : ℝ × ℝ) := (z.2,b z.swap)
  have h₁ : LeftInverse G (graph f) := fun z => Prod.ext rfl (hl z.1 z.2)
  have h₂ : RightInverse G (graph f) := fun z => Prod.ext (hr z.2 z.1) rfl
  have hg : ContMDiff plane plane ∞ G := by
    intro z
    obtain ⟨w,rfl⟩ := h₂.surjective z
    have h := graph_local (f := f) (z := w) (Eventually.of_forall (fun _ => hf.contDiffAt))
      (hp w.1 w.2).ne'
    apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
    filter_upwards [h.localInverse_eventuallyEq_right] with u hu
    exact h₁.injective ((h₂ u).trans hu.symm)
  have h : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.mp hg
  exact (h.comp (contDiff_snd.prodMk contDiff_fst)).snd

lemma support_bijective (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s t, 0 < deriv (fun u => f (s,u)) t)
    (he : ∀ s t, t ∉ Icc (-2) 2 → f (s,t) = t) (s : ℝ) :
    Bijective (fun t => f (s,t)) := by
  refine ⟨(strictMono_of_deriv_pos (hp s)).injective,?_⟩
  intro t
  let a := min (-3) t
  let b := max 3 t
  have h₁ : a ≤ t := min_le_right _ _
  have h₂ : t ≤ b := le_max_right _ _
  have ha : f (s,a) = a := he _ _ (fun h => by
    linarith [h.1,show a ≤ -3 from min_le_left _ _])
  have hb : f (s,b) = b := he _ _ (fun h => by
    linarith [h.2,show 3 ≤ b from le_max_left _ _])
  have hc : Continuous (fun u => f (s,u)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (h₁.trans h₂) hc.continuousOn
    (show t ∈ Icc (f (s,a)) (f (s,b)) from ⟨ha.trans_le h₁,h₂.trans_eq hb.symm⟩)
  exact ⟨u,hu⟩

lemma of_forward {y : ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s t, 0 < deriv (fun u => f (s,u)) t)
    (he : ∀ s t, t ∉ Icc (-2) 2 → f (s,t) = t)
    (h₀ : ∀ t, f (0,t) = t) (h₁ : ∀ t, |t| ≤ 1 → f (1,t) = t+y) :
    Nonempty (Slide y) := by
  have h := support_bijective hf hp he
  let b (z : ℝ × ℝ) := invFun (fun u => f (z.1,u)) z.2
  have hl (s t : ℝ) : b (s,f (s,t)) = t := leftInverse_invFun (h s).1 t
  have hr (s t : ℝ) : f (s,b (s,t)) = t := invFun_eq ((h s).2 t)
  exact ⟨⟨f,b,hf,back_smooth hf hp hl hr,hl,hr,he,h₀,h₁⟩⟩

theorem small : ∀ᶠ y in 𝓝 (0:ℝ), Nonempty (Slide y) := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨C,hC⟩ := β.hasCompactSupport.deriv.exists_bound_of_continuous
    (hβ.continuous_deriv (by simp))
  have he : ∀ᶠ y in 𝓝 (0:ℝ), |y| * C < 1 :=
    (continuous_id.abs.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp : |(0:ℝ)| * C < 1))
  filter_upwards [he] with y hy
  let f (z : ℝ × ℝ) := z.2 + (y*smoothTransition z.1)*β z.2
  have hf : ContDiff ℝ ∞ f :=
    contDiff_snd.add ((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).mul
      (hβ.comp contDiff_snd))
  apply of_forward hf
  · intro s t
    have hd : HasDerivAt (fun u => f (s,u)) (1+(y*smoothTransition s)*deriv β t) t :=
      (hasDerivAt_id' _).add (((hβ.differentiable (by simp)) t).hasDerivAt.const_mul (y*smoothTransition s))
    rw [hd.deriv]
    have h : |(y*smoothTransition s)*deriv β t| < 1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
      apply lt_of_le_of_lt _ hy
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _))
        (by simpa [Real.norm_eq_abs] using hC t) (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp h).1]
  · intro s t ht
    have hb : β t = 0 := β.zero_of_le_dist (by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact le_of_not_ge fun h => ht (abs_le.mp h))
    simp [f,hb]
  · intro t
    simp [f,smoothTransition.zero]
  intro t ht
  have hb : β t = 1 := β.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact ht)
  simp [f,hb,smoothTransition.one]

lemma back_fixed {y : ℝ} (D : Slide y) (s t : ℝ) (ht : t ∉ Icc (-2) 2) : D.back (s,t) = t :=
  (congrArg (fun u => D.back (s,u)) (D.fixed s t ht).symm).trans (D.left s t)

end Slide

end TwoLink.External.Curve
