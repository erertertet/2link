module

public import TwoLink.External.CurveRotate
public import TwoLink.External.CurveLocal

/-!
# Angle coordinates in a surface tube

All circle parameters here count full turns. We work with real local
coordinates, including at the seam of a parametrized annulus.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold NormalForm
open scoped ContDiff Manifold Real

lemma rotate_rep (x y : Sphere 1) : ∃ r ∈ Ico (0:ℝ) 1, rotate r x = y := by
  obtain ⟨r,rfl⟩ := rotate_surjective x y
  exact ⟨Int.fract r,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    rotate_eq_iff.mpr ⟨-⌊r⌋,by rw [Int.cast_neg,← sub_eq_add_neg]; rfl⟩⟩

lemma rotate_inj {x : Sphere 1} {r s : ℝ} (h₁ : r < s+1) (h₂ : s < r+1)
    (h : rotate r x = rotate s x) : r = s := by
  obtain ⟨n,rfl⟩ := rotate_eq_iff.mp h
  have hi : (n:ℝ) < 1 := by linarith
  have hj : (-1:ℝ) < n := by linarith
  norm_cast at hi hj
  rw [show n = 0 by omega,Int.cast_zero,add_zero]

lemma rotate_local (x : Sphere 1) :
    IsLocalDiffeomorph 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t => rotate t x) := by
  let f := fun t => rotate t x
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ f := rotate_smooth contMDiff_id contMDiff_const
  intro t
  refine local_of_mfderiv (by simp) (by simp [ModelWithCorners.IsInteriorPoint])
    (by simp [ModelWithCorners.IsInteriorPoint]) (Eventually.of_forall hs) ?_
  have hd : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (Spin.unit ∘ f) c t := by
    have he : Spin.unit ∘ f = fun u => Complex.exp (↑(2*π*u) * Complex.I) * Spin.unit x := by
      ext u
      simp only [Function.comp_apply,f,rotate,Spin.unit_vector,Circle.coe_mul,Circle.coe_exp]
      rfl
    rw [he]
    have hu : HasDerivAt (fun u => 2*π*u) (2*π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2*π)
    refine ⟨_,?_,(hu.ofReal_comp.mul_const Complex.I).cexp.mul_const (Spin.unit x)⟩
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)) (Spin.unit_ne _)
  obtain ⟨c,hc,hd⟩ := hd
  have hi : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (Spin.unit ∘ f) t) := by
    rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Spin.unit (f t))).symm.injective.comp
      ((smul_left_injective ℝ hc).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective)
  rw [mfderiv_comp t ((Spin.unit_smooth _).mdifferentiableAt (by simp))
    ((hs t).mdifferentiableAt (by simp))] at hi
  exact fun _ _ h => hi (congrArg (mfderiv (𝓡 1) 𝓘(ℝ,ℂ) Spin.unit (f t)) h)

abbrev plane := 𝓘(ℝ,ℝ × ℝ)

def angles (a : Sphere 1) (z : ℝ × ℝ) := (rotate z.1 a,z.2)

lemma angles_local (a : Sphere 1) : IsLocalDiffeomorph plane Tube.model ∞ (angles a) := by
  intro z
  have h := change_of_local (rotate_local a z.1)
  let G := (rotate_local a z.1).localInverse
  refine local_of_change (v := fun y : Sphere 1 × ℝ => (G y.1,y.2))
    (y := angles a z) ⟨rfl,?_,?_,?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually h.forward] with w hw
    exact (hw.comp w (contDiff_fst.contMDiff w)).prodMk (contDiff_snd.contMDiff w)
  · filter_upwards [continuousAt_fst.eventually h.backward] with w hw
    exact (hw.comp w contMDiffAt_fst).prodMk_space contMDiffAt_snd
  · filter_upwards [continuousAt_fst.eventually h.left] with w hw
    exact Prod.ext hw rfl
  · filter_upwards [continuousAt_fst.eventually h.right] with w hw
    exact Prod.ext hw rfl

lemma plane_local {f g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hl : LeftInverse g f) (hr : RightInverse g f) : IsLocalDiffeomorph plane plane ∞ f :=
  fun z => local_of_change (v := g) (y := f z) ⟨rfl,Eventually.of_forall hf.contMDiff,
    Eventually.of_forall hg.contMDiff,Eventually.of_forall hl,Eventually.of_forall hr⟩

def cover (a : Sphere 1) (L : ℝ) (z : ℝ × ℝ) := (rotate (z.1/L) a,z.2)

lemma cover_local (a : Sphere 1) {L : ℝ} (hL : 0 < L) :
    IsLocalDiffeomorph plane Tube.model ∞ (cover a L) := by
  have ht : IsLocalDiffeomorph plane plane ∞
      (fun z : ℝ × ℝ => (z.1/L,z.2)) :=
    plane_local (g := fun z => (z.1*L,z.2)) (by fun_prop) (by fun_prop)
      (fun _ => Prod.ext (div_mul_cancel₀ _ hL.ne') rfl)
      (fun _ => Prod.ext (mul_div_cancel_right₀ _ hL.ne') rfl)
  exact fun z => (ht z).comp _ _ (angles_local a _)

namespace Tube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X] {U : Tube X}

def standard (U : Tube X) (a : Sphere 1) (c : ℝ) (z : ℝ × ℝ) := U.map (rotate z.2 a,z.1-c)

lemma standard_local (hU : U.Smooth) (a : Sphere 1) (c : ℝ) :
    IsLocalDiffeomorph plane (𝓡 2) ∞ (U.standard a c) := by
  have ht : IsLocalDiffeomorph plane plane ∞
      (fun z : ℝ × ℝ => (z.2,z.1-c)) :=
    plane_local (g := fun z => (z.2+c,z.1)) (by fun_prop) (by fun_prop)
      (fun _ => Prod.ext (sub_add_cancel _ _) rfl)
      (fun _ => Prod.ext rfl (add_sub_cancel_right _ _))
  exact fun z => ((ht z).comp _ _ (angles_local a _)).comp _ _ (hU _)

omit [ChartedSpace (E 2) X] in
@[simp] lemma standard_axis (a : Sphere 1) (c t : ℝ) :
    U.standard a c (t,0) = U.map (a,t-c) := by simp [standard,rotate_zero]

end Tube
end TwoLink.External.Curve
