module

public import TwoLink.External.UncapCone
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Blowing a puncture up to a ball

Stretch just the radial coordinate. The stretch is the identity for large radii,
so it extends by the identity outside any Euclidean coordinate neighborhood.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Metric Function Filter Manifold Uncap
open scoped ContDiff Manifold

structure Stretch (R : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  positive : ∀ x, 0 < deriv f x
  center : f 0 = R
  fixed : ∃ B : ℝ, ∀ x, B ≤ x → f x = x

theorem exists_stretch {R : ℝ} (hR : 0 < R) : Nonempty (Stretch R) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M,hM⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  let C := R*M+1
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨⟨fun r => r + R * b (r/C),
    contDiff_id.add (contDiff_const.mul (hb.comp (contDiff_id.div_const C))),?_,?_,?_⟩⟩
  · intro r
    have h := (hb.differentiable (by simp) (r/C)).hasDerivAt
    have hd := (hasDerivAt_id' r).add
      ((h.comp r ((hasDerivAt_id' r).div_const C)).const_mul R)
    refine hd.deriv.symm ▸ ?_
    have h1 := hM (r/C)
    rw [Real.norm_eq_abs,abs_le] at h1
    field_simp
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hR.le]
  · rw [zero_div, b.one_of_mem_closedBall (by simp [b]), zero_add,mul_one]
  · refine ⟨2*C, fun x hx => ?_⟩
    have hz : b.rOut ≤ dist (x/C) 0 := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact ((le_div_iff₀ hc).mpr hx).trans (le_abs_self _)
    rw [b.zero_of_le_dist hz,mul_zero,add_zero]

namespace Stretch

variable {R : ℝ} (S : Stretch R)

lemma strict : StrictMono S.f := strictMono_of_deriv_pos S.positive

lemma above {r : ℝ} (h : 0 < r) : R < S.f r := S.center.ge.trans_lt (S.strict h)

lemma regular (r : ℝ) : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) S.f r := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv,(S.smooth.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv]
  have hi : Injective (ContinuousLinearMap.toSpanSingleton ℝ (deriv S.f r)) :=
    fun _ _ h => mul_right_cancel₀ (S.positive r).ne' h
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm.injective.comp
    (hi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective)

def blow (x : E 5) : E 5 := out (n := 4) (Prod.map id S.f (polar x))

local instance : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩

lemma angle_radius (hR : 0 < R) {x : E 5} (hx : x ≠ 0) :
    polar (S.blow x) = Prod.map id S.f (polar (n := 4) x) :=
  polar_out _ (hR.trans (S.above (norm_pos_iff.mpr hx)))

lemma radius (hR : 0 < R) {x : E 5} (hx : x ≠ 0) : R < ‖S.blow x‖ := by
  have h : ‖S.blow x‖ = S.f ‖x‖ := congrArg Prod.snd (S.angle_radius hR hx)
  exact h.symm ▸ S.above (norm_pos_iff.mpr hx)

lemma blow_inj (hR : 0 < R) : InjOn S.blow {0}ᶜ := by
  intro x hx y hy e
  have h := (injective_id.prodMap S.strict.injective)
    ((S.angle_radius hR hx).symm.trans ((congrArg (polar (n := 4)) e).trans
      (S.angle_radius hR hy)))
  exact (out_polar (n := 4) hx).symm.trans ((congrArg out h).trans (out_polar hy))

lemma blow_fixed : ∃ B : ℝ, ∀ x, B < ‖x‖ → S.blow x = x := by
  obtain ⟨B,hB⟩ := S.fixed
  refine ⟨max B 0, fun x hx => ?_⟩
  have h : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) hx)
  have e : Prod.map id S.f (polar (n := 4) x) = polar x :=
    Prod.ext rfl (hB _ ((le_max_left _ _).trans hx.le))
  rw [blow,e,out_polar h]

lemma blow_smooth {x : E 5} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ S.blow x := by
  have ho : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ out :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  have hs : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ (Prod.map id S.f) :=
    (show ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ (@Prod.fst (Sphere 4) ℝ) from
      contMDiff_fst).prodMk (S.smooth.contMDiff.comp contMDiff_snd)
  exact ((ho.comp hs) _).comp x (polar_smooth hx)

lemma blow_regular (hR : 0 < R) {x : E 5} (hx : x ≠ 0) :
    IsDiffImmersionAt (𝓡 5) (𝓡 5) S.blow x := by
  have hi : IsDiffImmersionAt (𝓡 4) (𝓡 4) id (polar (n := 4) x).1 := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  have ho := out_regular (Prod.map id S.f (polar (n := 4) x))
    (hR.trans (S.above (norm_pos_iff.mpr hx)))
  have hd : IsDiffImmersionAt ((𝓡 4).prod 𝓘(ℝ,ℝ)) ((𝓡 4).prod 𝓘(ℝ,ℝ))
      (Prod.map id S.f) (polar (n := 4) x) := hi.prodMap (S.regular _)
  exact (ho.comp hd).comp (polar_regular hx)

end Stretch

end TwoLink.External.Engulf
