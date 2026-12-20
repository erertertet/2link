module

public import TwoLink.External.FrameField
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of stable frames by local diffeomorphisms

Compute the differential in two ordinary target charts. This gives
smooth dependence of the differential and of its inverse, even if the
local diffeomorphism is only defined on a neighborhood of the image of
the parameter map.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  [TopologicalSpace Z] [ChartedSpace (E 5) Z]
  {g : Y → Z} {y p : Y} {q : Z}

def chartDerivative (p : Y) (q : Z) (g : Y → Z) (y : Y) : E 5 →L[ℝ] E 5 :=
  fderiv ℝ ((chart q ∘ g) ∘ (chart p).symm) (chart p y)

variable [IsManifold (𝓡 5) ∞ Y] [IsManifold (𝓡 5) ∞ Z]

lemma chart_written (hp : y ∈ (chart p).source) (hq : g y ∈ (chart q).source)
    (hg : ContMDiffAt (𝓡 5) (𝓡 5) ∞ g y) :
    ContDiffAt ℝ ∞ ((chart q ∘ g) ∘ (chart p).symm) (chart p y) := by
  have h₁ : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart q ∘ g) ((chart p).symm (chart p y)) := by
    rw [(chart p).left_inv hp]
    exact (contMDiffOn_chart.contMDiffAt ((chart q).open_source.mem_nhds hq)).comp y hg
  exact contMDiffAt_iff_contDiffAt.mp (h₁.comp _
    (contMDiffOn_chart_symm.contMDiffAt ((chart p).open_target.mem_nhds
      ((chart p).map_source hp))))

lemma chartDerivative_smooth (hp : y ∈ (chart p).source) (hq : g y ∈ (chart q).source)
    (hg : ContMDiffAt (𝓡 5) (𝓡 5) ∞ g y) :
    ContMDiffAt (𝓡 5) 𝓘(ℝ,E 5 →L[ℝ] E 5) ∞ (chartDerivative p q g) y :=
  ((chart_written hp hq hg).fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y
    (contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp))

lemma chartDerivative_apply (hp : y ∈ (chart p).source) (hq : g y ∈ (chart q).source)
    (hg : ContMDiffAt (𝓡 5) (𝓡 5) ∞ g y) (v : TangentSpace (𝓡 5) y) :
    chartDerivative p q g y (coord p y v) = coord q (g y) (mfderiv (𝓡 5) (𝓡 5) g y v) := by
  let F := (chart q ∘ g) ∘ (chart p).symm
  have he : F ∘ chart p =ᶠ[𝓝 y] chart q ∘ g := by
    filter_upwards [(chart p).open_source.mem_nhds hp] with z hz
    simp [F,(chart p).left_inv hz]
  have hd := (chart_written hp hq hg).differentiableAt (by simp)
  have h : mvfderiv (𝓡 5) (F ∘ chart p) y = mvfderiv (𝓡 5) (chart q ∘ g) y := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rfl
  have hv := DFunLike.congr_fun h v
  rw [mvfderiv_comp_apply y hd.mdifferentiableAt
    ((mdifferentiable_chart p).mdifferentiableAt hp),mvfderiv_eq_fderiv,
    mvfderiv_comp_apply y ((mdifferentiable_chart q).mdifferentiableAt hq)
      (hg.mdifferentiableAt (by simp))] at hv
  exact hv

lemma chartDerivative_invertible (hp : y ∈ (chart p).source) (hq : g y ∈ (chart q).source)
    (hg : IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ g y) :
    (chartDerivative p q g y).IsInvertible := by
  let D := chartDerivative p q g y
  have hi : Injective D := by
    intro v w h
    obtain ⟨v,rfl⟩ := (coord_bijective hp).2 v
    obtain ⟨w,rfl⟩ := (coord_bijective hp).2 w
    unfold D at h
    rw [chartDerivative_apply hp hq hg.contMDiffAt,chartDerivative_apply hp hq hg.contMDiffAt] at h
    have he : v = w := (hg.mfderivToContinuousLinearEquiv (by simp)).injective
      ((coord_bijective hq).1 h)
    rw [he]
  have hs := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),rfl⟩


namespace Stable

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ A H} {f : M → Y} {k : ℕ}

/-- Push the frame along a local diffeomorphism on the image of f. -/
def push (T : Stable I f k) (hf : ContMDiff I (𝓡 5) ∞ f)
    (hg : ∀ x, IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ g (f x)) :
    Stable I (g ∘ f) k where
  basis x := (T.basis x).trans
    (((hg x).mfderivToContinuousLinearEquiv (by simp)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (E k)))
  smooth q x hx := by
    let p := f x
    have hp : f x ∈ (chart p).source := mem_chart_source _ _
    have hd := (chartDerivative_smooth hp hx (hg x).contMDiffAt).comp x (hf x)
    have h := (hd.clm_prodMap (contMDiffAt_const (c := ContinuousLinearMap.id ℝ (E k)))).clm_comp
      (T.smooth p x hp)
    apply h.congr_of_eventuallyEq
    filter_upwards [(hf x).continuousAt.eventually ((chart p).open_source.mem_nhds hp),
      ((hg x).contMDiffAt.comp x (hf x)).continuousAt.eventually
        ((chart q).open_source.mem_nhds hx)] with z hz hz'
    ext v : 1
    exact Prod.ext (chartDerivative_apply hz hz' (hg z).contMDiffAt
      (T.basis z v).1).symm rfl

/-- Pull a frame back through the differential of a local diffeomorphism.
Only the composition has to be framed, even if the map is not globally
injective. -/
def pull (T : Stable I (g ∘ f) k) (hf : ContMDiff I (𝓡 5) ∞ f)
    (hg : ∀ x, IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ g (f x)) :
    Stable I f k where
  basis x := (T.basis x).trans
    (((hg x).mfderivToContinuousLinearEquiv (by simp)).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ (E k)))
  smooth p x hx := by
    let q := g (f x)
    have hq : g (f x) ∈ (chart q).source := mem_chart_source _ _
    have hd := (chartDerivative_smooth hx hq (hg x).contMDiffAt).comp x (hf x)
    have hi := (chartDerivative_invertible hx hq (hg x)).contDiffAt_map_inverse.contMDiffAt.comp
      x (f := chartDerivative p q g ∘ f) hd
    have h := (hi.clm_prodMap (contMDiffAt_const (c := ContinuousLinearMap.id ℝ (E k)))).clm_comp
      (T.smooth q x hq)
    apply h.congr_of_eventuallyEq
    filter_upwards [(hf x).continuousAt.eventually ((chart p).open_source.mem_nhds hx),
      ((hg x).contMDiffAt.comp x (hf x)).continuousAt.eventually
        ((chart q).open_source.mem_nhds hq)] with z hz hz'
    ext v : 1
    refine Prod.ext ?_ rfl
    let e := (hg z).mfderivToContinuousLinearEquiv (by simp)
    let w := (T.basis z v).1
    change coord p (f z) (e.symm w) =
      (chartDerivative p q g (f z)).inverse (coord q (g (f z)) w)
    symm
    apply (chartDerivative_invertible hz hz' (hg z)).inverse_apply_eq.mpr
    rw [chartDerivative_apply hz hz' (hg z).contMDiffAt]
    exact congrArg (coord q _) (e.apply_symm_apply w).symm

end Stable

end TwoLink.External.FrameTube
