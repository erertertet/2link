module

public import TwoLink.External.FrameCancel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent stabilization on the ordinary sphere

The differential of normalization together with the differential of
the radius identifies the ambient Euclidean space with the
sphere tangent space plus a trivial line. In a target chart the first
component followed by the differential of an embedding can be computed
by differentiating an ordinary function of Euclidean variables.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {m : ℕ}

local instance : Fact (Module.finrank ℝ (E (m+1)) = m + 1) := ⟨finrank_euclideanSpace_fin⟩

open Classical in
def angle (z : E (m+1)) : Sphere m :=
  if h : z ≠ 0 then ⟨normalize z,by simp [normalize_unit h]⟩ else ⟨axis m,by simp [axis_unit]⟩

lemma angle_val {z : E (m+1)} (hz : z ≠ 0) : (angle z).val = normalize z := by
  simp [angle,hz]

lemma sphere_nonzero (x : Sphere m) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

@[simp] lemma angle_sphere (x : Sphere m) : angle x.val = x := by
  apply Subtype.ext
  rw [angle_val (sphere_nonzero x)]
  simp [normalize]

lemma angle_smooth {z : E (m+1)} (hz : z ≠ 0) :
    ContMDiffAt (𝓡 (m+1)) (𝓡 m) ∞ angle z := by
  let U : TopologicalSpace.Opens (E (m+1)) := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hs : ContMDiff (𝓡 (m+1)) (𝓡 (m+1)) ∞ (fun y : U => normalize y.val) := by
    intro y
    exact (normalize_smooth y.property).contMDiffAt.comp y (contMDiff_subtypeVal y)
  have hm (y : U) : normalize y.val ∈ sphere (0 : E (m+1)) 1 := by
    simp [normalize_unit (show y.val ≠ 0 from y.property)]
  have ha : ContMDiff (𝓡 (m+1)) (𝓡 m) ∞ (fun y : U => angle y.val) := by
    refine (hs.codRestrict_sphere (n := m) hm).congr ?_
    exact fun y => Subtype.ext (angle_val y.property)
  exact (contMDiffAt_subtype_iff (f := angle) (x := (⟨z,hz⟩ : U))).mp (ha _)

lemma polar_immersion (x : Sphere m) : IsDiffImmersionAt (𝓡 (m+1)) ((𝓡 m).prod 𝓘(ℝ,ℝ))
    (fun z : E (m+1) => (angle z,‖z‖)) x.val := by
  have ha := angle_smooth (sphere_nonzero x)
  have hr : ContDiffAt ℝ ∞ norm x.val := contDiffAt_norm ℝ (sphere_nonzero x)
  have h : ContMDiff ((𝓡 m).prod 𝓘(ℝ,ℝ)) (𝓡 (m+1)) ∞ (fun p : Sphere m × ℝ => p.2 • p.1.val) :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  apply IsDiffImmersionAt.of_comp
    ((ha.prodMk hr.contMDiffAt).mdifferentiableAt (by simp))
    ((h _).mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt (𝓡 (m+1)) (𝓡 (m+1)) id x.val := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  apply hi.congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show x.val ∈ ({0} : Set (E (m+1)))ᶜ from sphere_nonzero x)] with z hz
  change ‖z‖ • (angle z).val = z
  rw [angle_val hz,normalize,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

def tangent (x : Sphere m) : E (m+1) →L[ℝ] TangentSpace (𝓡 m) x :=
  (tangentSpaceCast (𝓡 m) (angle x.val) x).toContinuousLinearMap.comp
    ((mfderiv (𝓡 (m+1)) (𝓡 m) angle x.val).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm.toContinuousLinearMap)

def radius (x : Sphere m) : E (m+1) →L[ℝ] ℝ := fderiv ℝ norm x.val

lemma tangent_radius_inj (x : Sphere m) : Injective ((tangent x).prod (radius x)) := by
  have hi := (polar_immersion x).mfderiv_injective
  have ha := (angle_smooth (sphere_nonzero x)).mdifferentiableAt (by simp)
  have hr : ContDiffAt ℝ ∞ norm x.val := contDiffAt_norm ℝ (sphere_nonzero x)
  rw [mfderiv_prodMk ha (hr.contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hi
  intro v w h
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm.injective
  apply hi
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma tangent_radius_surj (x : Sphere m) : Surjective ((tangent x).prod (radius x)) := by
  let A := (tangent x).prod (radius x)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) ?_).mp (tangent_radius_inj x)
  rw [Module.finrank_prod,(tangentSpaceCastModel (𝓡 m) x).toLinearEquiv.finrank_eq,
    Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]

lemma radius_smooth : Smooth (radius (m := m)) := by
  intro x
  have h : ContDiffAt ℝ ∞ norm x.val := contDiffAt_norm ℝ (sphere_nonzero x)
  exact (h.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x (contMDiff_coe_sphere (E := E (m+1)) (n := m) x)


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y]
  {f : Sphere m → Y} {p : Y} {x : Sphere m}

def tangentChart (f : Sphere m → Y) (p : Y) (x : Sphere m) : E (m+1) →L[ℝ] E 5 :=
  fderiv ℝ ((chart p ∘ f) ∘ angle) x.val

lemma tangent_chart_apply (hf : GP.Smooth f) (hx : f x ∈ (chart p).source) (v : E (m+1)) :
    tangentChart f p x v = coord p (f x) (mfderiv (𝓡 m) (𝓡 5) f x (tangent x v)) := by
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (f x) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hx)
  have he := mvfderiv_comp_apply_of_eq x.val
    ((hc.comp _ (hf x)).mdifferentiableAt (by simp))
    ((angle_smooth (sphere_nonzero x)).mdifferentiableAt (by simp))
    (angle_sphere x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm v)
  rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at he
  exact he.trans (mvfderiv_comp_apply x (hc.mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp)) (tangent x v))

lemma tangent_chart_smooth (hf : GP.Smooth f) (hx : f x ∈ (chart p).source) :
    SmoothAt (tangentChart f p) x := by
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (f x) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hx)
  have hd : ContMDiffAt (𝓡 m) (𝓡 5) ∞ (chart p ∘ f) (angle x.val) := by
    rw [angle_sphere]
    exact hc.comp _ (hf x)
  have h := contMDiffAt_iff_contDiffAt.mp (hd.comp x.val (angle_smooth (sphere_nonzero x)))
  exact (h.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x
    (contMDiff_coe_sphere (E := E (m+1)) (n := m) x)

end TwoLink.External.FrameTube
