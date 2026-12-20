module

public import TwoLink.External.CurveJacobian
public import TwoLink.External.CurveTransverse

/-!
# A one-variable test for transverse intersection

In a tube U, pair the normal coordinate of T with the transverse
parameter of U. The resulting Jacobian is nonzero exactly when the
normal coordinate of T has nonzero derivative along the core of U.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

def graph (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := (f z,z.1)

lemma vertical_deriv (hs : DifferentiableAt ℝ f z) :
    deriv (fun r => f (z.1,r)) z.2 = fderiv ℝ f z (0,1) :=
  (hs.hasFDerivAt.comp_hasDerivAt z.2
    (hasFDerivAt_prodMk_right z.1 z.2).hasDerivAt).deriv

lemma graph_det (hs : DifferentiableAt ℝ f z) :
    LinearMap.det (fderiv ℝ (graph f) z).toLinearMap = -deriv (fun r => f (z.1,r)) z.2 := by
  rw [vertical_deriv hs,det_plane]
  have he : HasFDerivAt (graph f) ((fderiv ℝ f z).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    hs.hasFDerivAt.prodMk hasFDerivAt_fst
  rw [he.fderiv]
  simp

lemma graph_local (hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (hd : deriv (fun r => f (z.1,r)) z.2 ≠ 0) :
    IsLocalDiffeomorphAt plane plane ∞ (graph f) z := by
  apply plane_local_of_det
  · filter_upwards [hs] with w hw
    exact hw.prodMk contDiffAt_fst
  rw [graph_det (hs.self_of_nhds.differentiableAt (by simp))]
  exact neg_ne_zero.mpr hd

lemma graph_bijective (hs : DifferentiableAt ℝ f z) :
    Bijective (mfderiv plane plane (graph f) z) ↔ deriv (fun r => f (z.1,r)) z.2 ≠ 0 := by
  rw [plane,mfderiv_eq_fderiv]
  let d := fderiv ℝ (graph f) z
  refine (show _ ↔ Bijective d.toLinearMap from
    (Bijective.of_comp_iff'
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (graph f z)).symm.bijective
      (d ∘ NormedSpace.fromTangentSpace (𝕜 := ℝ) z)).trans
      (Bijective.of_comp_iff d (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).bijective)).trans ?_
  rw [Bijective,← LinearMap.injective_iff_surjective,and_self,← LinearMap.ker_eq_bot,
    ← LinearMap.isUnit_iff_ker_eq_bot,LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  unfold d
  rw [graph_det hs,neg_ne_zero]

namespace Tube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X] {T U : Tube X}
  {a : Sphere 1} {r : ℝ}

lemma transverse_iff (hT : T.Smooth) (hU : U.Smooth)
    (hp : U.core (rotate r a) ∈ T.trace) :
    T.TransverseAt U (U.core (rotate r a)) ↔
      deriv (fun s => T.scalar (U.core (rotate s a))) r ≠ 0 := by
  let F := fun x => (T.scalar x,U.scalar x)
  let g := U.standard a 0
  let f := T.scalar ∘ g
  let z := ((0:ℝ),r)
  have he : g z = U.core (rotate r a) := by simp [g,z,standard,core]
  have hp' : g z ∈ T.trace ∩ U.trace := by rw [he];exact ⟨hp,U.core_mem _⟩
  have hf := pair_smooth hT hU hp'
  have hg := standard_local hU a 0 z
  have hs : DifferentiableAt ℝ f z :=
    (contMDiffAt_iff_contDiffAt.mp ((hT.scalar (T.trace_subset hp'.1)).comp z
      hg.contMDiffAt)).differentiableAt (by simp)
  have he' : F ∘ g = graph f := by
    ext w
    · rfl
    simp [F,g,standard,scalar_map,graph]
  have hd : Bijective (mfderiv plane plane (graph f) z) ↔ T.TransverseAt U (g z) := by
    rw [← he',mfderiv_comp z (hf.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp))]
    exact Bijective.of_comp_iff (mfderiv (𝓡 2) plane F (g z))
      (hg.mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [he,graph_bijective hs] at hd
  simpa only [f,g,z,comp_apply,standard,sub_zero,core] using hd.symm


lemma transverse_param (hT : T.Smooth) (hU : U.Smooth)
    {t : ℝ} {s : ℝ → ℝ} (hs : DifferentiableAt ℝ s t)
    (hp : U.core (rotate (s t) a) ∈ T.trace) :
    deriv (fun u => T.scalar (U.core (rotate (s u) a))) t ≠ 0 ↔
      T.TransverseAt U (U.core (rotate (s t) a)) ∧ deriv s t ≠ 0 := by
  let f := fun r => T.scalar (U.core (rotate r a))
  have hf : DifferentiableAt ℝ f (s t) := by
    have hh := ((hU (rotate (s t) a,0)).contMDiffAt.comp (s t)
      ((rotate_local a _).contMDiffAt.prodMk contMDiffAt_const))
    exact (contMDiffAt_iff_contDiffAt.mp ((hT.scalar (T.trace_subset hp)).comp (s t) (f := fun r => U.core (rotate r a))
      hh)).differentiableAt (by simp)
  change deriv (f ∘ s) t ≠ 0 ↔ _
  rw [deriv_comp t hf hs,mul_ne_zero_iff,transverse_iff hT hU hp]

end Tube
end TwoLink.External.Curve
