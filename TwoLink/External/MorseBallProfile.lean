module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# A smooth radial height with specified germs at the center and boundary
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology
open Function Set Filter Real

structure Profile (c : ℝ) where
  scale : ℝ
  pos : 0 < scale
  cut : ℝ
  small : 0 < cut
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  near : ∀ t, t < cut → g t = c + (scale*t)^2
  far : ∀ᶠ t in 𝓝 (1:ℝ), g t = t
  regular : ∀ t ∈ Ioc 0 1, 0 < deriv g t

namespace Profile

variable {c : ℝ} (P : Profile c)

lemma zero : P.g 0 = c := by simp [P.near _ P.small]

lemma one : P.g 1 = 1 := P.far.self_of_nhds

lemma strict : StrictMonoOn P.g (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.smooth.continuous.continuousOn
  rw [interior_Icc]
  exact fun t ht => P.regular t ⟨ht.1,ht.2.le⟩

lemma onto : Icc c 1 ⊆ P.g '' Icc 0 1 := by
  simpa only [P.zero,P.one] using
    intermediate_value_Icc zero_le_one (P.smooth.continuous.continuousOn (s := Icc 0 1))

lemma inverse {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ j : ℝ → ℝ, DifferentiableAt ℝ j (P.g t) ∧ ∀ᶠ r in 𝓝 t, j (P.g r) = r := by
  have hd : HasStrictDerivAt P.g (deriv P.g t) t :=
    P.smooth.contDiffAt.hasStrictDerivAt
      (P.smooth.differentiable (by simp) t).hasDerivAt (by simp)
  exact ⟨_,(hd.to_localInverse (P.regular _ ht).ne').hasDerivAt.differentiableAt,
    hd.eventually_left_inverse (P.regular _ ht).ne'⟩

theorem exists_profile (hc : 0 < c) (h : c < 1) : Nonempty (Profile c) := by
  let k := √((1-c)/4)
  let a := (c+1)/2
  let b := (1-a)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b,a]; linarith
  have hk : 0 < k := sqrt_pos.mpr (by linarith)
  let w : ℝ → ℝ := fun t => smoothTransition ((t-a)/b)
  let f : ℝ → ℝ := fun t => c+(k*t)^2
  let g : ℝ → ℝ := fun t => f t + w t * (t-f t)
  have fw : ContDiff ℝ ∞ w :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have ff : ContDiff ℝ ∞ f :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)
  have hw : Monotone w := fun x y hxy => smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hb.le)
  have hnear (t : ℝ) (ht : t < a) : g t = f t := by
    have hz : w t = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hb.le)
    simp [g,hz]
  refine ⟨⟨k,hk,a,ha,g,ff.add (fw.mul (contDiff_id.sub ff)),hnear,?_,?_⟩⟩
  · have hl : a+b < 1 := by dsimp [b,a]; linarith
    filter_upwards [lt_mem_nhds hl] with t ht
    have hz : w t = 1 := smoothTransition.one_of_one_le ((le_div_iff₀ hb).mpr (by linarith))
    simp [g,hz]
  intro t ht
  have hdf : HasDerivAt f (2 * (k*t) * k) t := by
    convert! ((((hasDerivAt_id' t).const_mul k).pow 2).const_add c) using 1
    norm_num
  have hp := ht.1
  have hd : 0 < 2 * (k*t) * k := by positivity
  by_cases hta : t < a
  · have he : g =ᶠ[𝓝 t] f := by
      filter_upwards [gt_mem_nhds hta] with r hr using hnear r hr
    rwa [he.deriv_eq,hdf.deriv]
  have hs : f t ≤ t := by
    have he : k^2 = (1-c)/4 := sq_sqrt (by linarith)
    have hl : t^2 ≤ 1 := by nlinarith [ht.2]
    dsimp [f]
    rw [mul_pow,he]
    dsimp [a] at hta
    nlinarith
  have hw₀ : 0 ≤ w t := smoothTransition.nonneg _
  have hw₁ : w t ≤ 1 := smoothTransition.le_one _
  have hw' := (fw.differentiable (by simp) t).hasDerivAt
  have hdg := hdf.add (hw'.mul ((hasDerivAt_id' t).sub hdf))
  rw [show deriv g t = _ from hdg.deriv]
  simp only [Pi.sub_apply]
  have hn := mul_nonneg (show 0 ≤ deriv w t from hw.deriv_nonneg) (sub_nonneg.mpr hs)
  rcases hw₀.eq_or_lt with he|he
  · rw [← he,zero_mul]
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hw₁) hd.le]

end Profile
end TwoLink.External.FibreBody.Height
