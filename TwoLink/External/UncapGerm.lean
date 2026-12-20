module

public import TwoLink.External.CapEnds
public import TwoLink.External.DiskEquator

/-!
# Straightening a cap germ in a Euclidean chart

Extend an invertible germ by a global diffeomorphism of Euclidean
space. A reflection before and after extension handles the negative
determinant case. No global orientation choice is needed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold Polar
open scoped ContDiff Manifold

variable {m n : ℕ}

lemma injective_of_immersion {f : E m → E n} {x : E m}
    (h : IsDiffImmersionAt (𝓡 m) (𝓡 n) f x) : Injective (fderiv ℝ f x) := by
  have hi := h.mfderiv_injective
  rw [mfderiv_eq_fderiv] at hi
  intro v w he
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hh : e.symm v = e.symm w := by
    apply hi
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
    simp only [e,ContinuousLinearEquiv.apply_symm_apply,he]
  exact e.symm.injective hh

lemma immersion_of_injective {f : E m → E n} {x : E m}
    (h : Injective (fderiv ℝ f x)) : IsDiffImmersionAt (𝓡 m) (𝓡 n) f x := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm.injective.comp
    (h.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective)

theorem extend {f : E 5 → E 5} {U : Set (E 5)}
    (hu : U ∈ 𝓝 0) (hf : ContDiffOn ℝ ∞ f U) (hi : Injective (fderiv ℝ f 0)) :
    ∃ A : Motion 5, A.map =ᶠ[𝓝 0] f := by
  have r : 0 < ‖f 0‖ + 1 := by positivity
  have hb : f 0 ∈ ball (0:E 5) (‖f 0‖ + 1) := by simp [mem_ball]
  rcases lt_or_gt_of_ne ((Motion.det_ne_zero _).mp hi) with h | h
  · let R := reverse 4
    let B : Motion 5 :=
      ⟨R.symm.toEquiv,R.symm.toContinuousLinearEquiv.contDiff,
        R.toContinuousLinearEquiv.contDiff⟩
    have he : 0 < LinearMap.det (fderiv ℝ (f ∘ R) 0).toLinearMap := by
      rw [det_reverse (hf.contDiffAt hu)]
      exact neg_pos.mpr h
    have hm : R ⁻¹' U ∈ 𝓝 (0 : E 5) :=
      R.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hu)
    obtain ⟨A,ha,_⟩ := Motion.localize r hm
      (hf.comp R.toContinuousLinearEquiv.contDiff.contDiffOn (mapsTo_preimage _ _)) he
      (by rw [comp_apply,map_zero]; exact hb)
    have ht := R.symm.continuous.continuousAt (x := 0) |>.tendsto
    rw [map_zero] at ht
    refine ⟨B.trans A,?_⟩
    filter_upwards [ht.eventually ha] with x hx
    change A.map (R.symm x) = f x
    rw [hx]
    exact congrArg f (R.apply_symm_apply x)
  · obtain ⟨A,ha,_⟩ := Motion.localize r hu hf h hb
    exact ⟨A,ha⟩

end TwoLink.External.Uncap
