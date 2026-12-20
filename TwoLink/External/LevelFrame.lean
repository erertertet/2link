module

public import TwoLink.External.FibreUniform
public import TwoLink.External.MorseRimInverse
public import TwoLink.External.CurveOrientation

/-!
# Orientation from a framed neighborhood of a surface

A product with three normal coordinates, locally diffeomorphic to a
stably framed five-manifold, gives a Jacobian for any parametrization
of the surface. The trivial summands are kept in a fixed order.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LevelFrame

open Function Set Filter Topology Manifold FrameTube FrameTube.Product NormalForm
open scoped ContDiff Topology Manifold

abbrev Plane := ℝ × ℝ
abbrev Domain := (Plane × ℝ) × E 2
abbrev Wide (k : ℕ) := Domain × E k
abbrev model := ((𝓡 2).prod 𝓘(ℝ,ℝ)).prod (𝓡 2)
abbrev point (z : Plane) : Domain := ((z,0),0)

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  [TopologicalSpace Y] [ChartedSpace (E 5) Y] {k : ℕ}

def enter (f : Plane → X) (u : Domain) : (X × ℝ) × E 2 := ((f u.1.1,u.1.2),u.2)

lemma enter_local {f : Plane → X} {z : Plane}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Domain) model ∞ (enter f) (point z) := by
  let back (p : (X × ℝ) × E 2) : Domain := ((hf.localInverse p.1.1,p.1.2),p.2)
  refine (show Change 𝓘(ℝ,Domain) model (enter f) back (point z) (enter f (point z)) from
    ⟨rfl,?_,?_,?_,?_⟩).local_diffeo
  · have ht : Tendsto (fun u : Domain => u.1.1) (𝓝 (point z)) (𝓝 z) :=
      (continuous_fst.fst.continuousAt)
    filter_upwards [ht.eventually (eventually_local hf)] with u hu
    have h₁ : ContDiffAt ℝ ∞ (fun u : Domain => u.1.1) u := by fun_prop
    have h₂ : ContDiffAt ℝ ∞ (fun u : Domain => u.1.2) u := by fun_prop
    exact ((hu.contMDiffAt.comp u h₁.contMDiffAt).prodMk h₂.contMDiffAt).prodMk
      contDiffAt_snd.contMDiffAt
  · have ht : Tendsto (fun u : (X × ℝ) × E 2 => u.1.1) (𝓝 (enter f (point z))) (𝓝 (f z)) :=
      continuous_fst.fst.continuousAt
    filter_upwards [ht.eventually (eventually_local hf.localInverse_isLocalDiffeomorphAt)] with u hu
    have h₁ : ContMDiffAt model (𝓡 2) ∞ (fun p : (X × ℝ) × E 2 => p.1.1) u :=
      contMDiffAt_fst.comp u contMDiffAt_fst
    have h₂ : ContMDiffAt model 𝓘(ℝ,ℝ) ∞ (fun p : (X × ℝ) × E 2 => p.1.2) u :=
      contMDiffAt_snd.comp u contMDiffAt_fst
    exact ((hu.contMDiffAt.comp u h₁).prodMk_space h₂).prodMk_space contMDiffAt_snd
  · have ht : Tendsto (fun u : Domain => u.1.1) (𝓝 (point z)) (𝓝 z) :=
      continuous_fst.fst.continuousAt
    filter_upwards [ht.eventually hf.localInverse_eventuallyEq_left] with u hu
    exact Prod.ext (Prod.ext hu rfl) rfl
  have ht : Tendsto (fun u : (X × ℝ) × E 2 => u.1.1) (𝓝 (enter f (point z))) (𝓝 (f z)) :=
    continuous_fst.fst.continuousAt
  filter_upwards [ht.eventually hf.localInverse_eventuallyEq_right] with u hu
  exact Prod.ext (Prod.ext hu rfl) rfl

def flatten (k : ℕ) : E (5+k) ≃L[ℝ] Wide k := ContinuousLinearEquiv.ofFinrankEq (by
  simp only [Wide,Domain,Plane,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin])

structure Block (X Y : Type) [TopologicalSpace X] [ChartedSpace (E 2) X]
    [TopologicalSpace Y] [ChartedSpace (E 5) Y] (k : ℕ) where
  e : (X × ℝ) × E 2 → Y
  regular : ∀ x, IsLocalDiffeomorphAt model (𝓡 5) ∞ e ((x,0),0)
  frame : Stable (𝓡 2) (fun x => e ((x,0),0)) k

namespace Block

variable (B : Block X Y k) {f : Plane → X} {z : Plane}

def map (f : Plane → X) : Domain → Y := B.e ∘ enter f

lemma regular_map (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Domain) (𝓡 5) ∞ (B.map f) (point z) :=
  (enter_local hf).comp (𝓡 5) Y (B.regular (f z))

def differential (f : Plane → X) (z : Plane) : Domain →L[ℝ] TangentSpace (𝓡 5) (B.map f (point z)) :=
  (mfderiv 𝓘(ℝ,Domain) (𝓡 5) (B.map f) (point z)).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (point z)).symm.toContinuousLinearMap

def matrix (f : Plane → X) (z : Plane) : Wide k →L[ℝ] Wide k :=
  (flatten k).toContinuousLinearMap.comp ((B.frame.basis (f z)).symm.toContinuousLinearMap.comp
    ((B.differential f z).prodMap (ContinuousLinearMap.id ℝ (E k))))

lemma bijective (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) :
    Bijective (B.matrix f z) := by
  have hd : Bijective (B.differential f z) :=
    (((B.regular_map hf).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (point z)).symm.bijective)
  exact (flatten k).bijective.comp ((B.frame.basis (f z)).symm.bijective.comp
    (hd.prodMap bijective_id))

def jac (f : Plane → X) (z : Plane) : ℝ := LinearMap.det (B.matrix f z).toLinearMap

lemma jac_ne (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f z) : B.jac f z ≠ 0 := by
  change LinearMap.det (B.matrix f z).toLinearMap ≠ 0
  rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot]
  exact (B.bijective hf).1

end Block
end TwoLink.External.LevelFrame
