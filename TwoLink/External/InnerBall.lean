module

public import TwoLink.External.Polar
public import Mathlib.LinearAlgebra.Determinant

/-!
# A common inner ball and an ambient change of coordinates

Separate the construction of a parametrized ball meeting the disks from
the relative disk theorem. Agreement with the inverse chart on a slightly
larger ball transports the collar on both sides of the cutting sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open scoped ContDiff Topology

variable {m : ℕ} {L U : TwoLink m}

/-- A smooth oriented parametrization on a neighborhood of the closed
half-ball. Its image lies in the interior of the standard unit ball. -/
structure BallChart where
  chart : E 5 → E 5
  radius : ℝ
  larger : (midpoint : ℝ) < radius
  smaller : radius < 1
  smooth : ContDiffOn ℝ ∞ chart (Metric.ball 0 radius)
  immersion : ∀ x ∈ Metric.ball (0 : E 5) radius, Function.Injective (fderiv ℝ chart x)
  inj : Set.InjOn chart (Metric.ball 0 radius)
  inside : Set.MapsTo chart (Metric.ball 0 radius) (Metric.ball 0 1)
  positive : 0 < LinearMap.det (fderiv ℝ chart 0).toLinearMap

/-- An ambient diffeomorphism fixed on a neighborhood of the outer sphere
and beyond. The inverse is required to be smooth as well. -/
structure AmbientMotion (n : ℕ) where
  map : E n ≃ E n
  smooth : ContDiff ℝ ∞ map
  inverse : ContDiff ℝ ∞ map.symm
  fixed : ∃ a : ℝ, a < 1 ∧ ∀ x, a ≤ ‖x‖ → map x = x

/-- The five-dimensional case for moving a ball in the slicing problem. -/
abbrev AmbientChange := AmbientMotion 5

/-- Local form of relative ambient extension for an oriented disk. -/
def RelativeDisk : Prop :=
  ∀ e : BallChart, ∃ (F : AmbientChange) (a : ℝ), (midpoint : ℝ) < a ∧ a < e.radius ∧
    ∀ x ∈ Metric.ball (0 : E 5) a, F.map (e.chart x) = x

/-- The chart identifies the prescribed seam and misses every point
of the outer portion of each filling on the closed inner ball. -/
structure InnerBall (D : SliceDisks L) (U : TwoLink m) extends BallChart where
  avoids : ∀ i x, (midpoint : ℝ) < ‖x‖ → ‖x‖ ≤ 1 →
    D.disk i x ∉ chart '' Metric.closedBall (0 : E 5) (midpoint : ℝ)
  collar : ∀ᶠ r : ℝ in 𝓝 (midpoint : ℝ), ∀ i (x : Sphere 2),
    chart (r • (U.component i x).val) = D.disk i (r • x.val)

/-- The remaining input about the relative placement of all the disks.
For each component count, the parametrized seam is chosen in advance. -/
def CommonBall : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ U : TwoLink n, ∀ (L : TwoLink n) (D : SliceDisks L),
    Nonempty (InnerBall D U)

namespace AmbientChange

variable (F : AmbientChange)

lemma derivative (x : E 5) : Function.Injective (fderiv ℝ F.map x) := by
  intro v w he
  have h := congrArg (fderiv ℝ F.map.symm (F.map x)) he
  change ((fderiv ℝ F.map.symm (F.map x)).comp (fderiv ℝ F.map x)) v =
    ((fderiv ℝ F.map.symm (F.map x)).comp (fderiv ℝ F.map x)) w at h
  rw [← fderiv_comp x (F.inverse.differentiable (by simp) _)
    (F.smooth.differentiable (by simp) _),F.map.symm_comp_self,fderiv_id] at h
  exact h

lemma inside : Set.MapsTo F.map (Metric.ball 0 1) (Metric.ball 0 1) := by
  obtain ⟨a,ha,hf⟩ := F.fixed
  intro x hx
  rw [Metric.mem_ball,dist_zero_right]
  by_contra! he
  have eq := F.map.injective (hf _ (ha.le.trans he))
  rw [eq] at he
  exact he.not_gt (by simpa [Metric.mem_ball] using hx)

/-- Transport the entire filling without changing its parametrized boundary. -/
def transport (D : SliceDisks L) : SliceDisks L where
  disk i := F.map ∘ D.disk i
  smooth i x hx := F.smooth.contDiffAt.comp x (D.smooth i x hx)
  immersion i x hx := by
    rw [fderiv_comp x (F.smooth.differentiable (by simp) _)
      ((D.smooth i x hx).differentiableAt (by simp))]
    exact (F.derivative _).comp (D.immersion i x hx)
  inj i := fun _ hx _ hy he => D.inj i hx hy (F.map.injective he)
  inside i := F.inside.comp (D.inside i)
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (D.disjoint hij) ⟨x,hx,rfl⟩ ⟨y,hy,F.map.injective he⟩
  collar := by
    obtain ⟨a,ha,hf⟩ := F.fixed
    obtain ⟨b,hb,hb',hd⟩ := D.collar
    refine ⟨max a b,hb.trans_le (le_max_right _ _),max_lt ha hb',?_⟩
    intro i x r hr
    have hbr := (le_max_right _ _).trans hr.1
    rw [Function.comp_apply,hd i x r ⟨hbr,hr.2⟩]
    apply hf
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (hb.trans_le hbr)] using
      (le_max_left _ _).trans hr.1

end AmbientChange

/-- Only the half-ball chart, its collar, and relative ambient extension
are used to put one family into round position. -/
theorem InnerBall.round {D : SliceDisks L} (B : InnerBall D U)
    (rel : RelativeDisk) : Nonempty (Round L U) := by
  obtain ⟨F,a,ha,_,hf⟩ := rel B.toBallChart
  refine ⟨⟨F.transport D,?_,?_⟩⟩
  · intro i x h₁ h₂
    change (midpoint : ℝ) < ‖F.map (D.disk i x)‖
    by_contra! h
    have hm : F.map (D.disk i x) ∈ Metric.closedBall (0 : E 5) (midpoint : ℝ) :=
      by simpa [Metric.mem_closedBall] using h
    apply B.avoids i x h₁ h₂
    exact ⟨_,hm,F.map.injective (hf _ (Metric.closedBall_subset_ball ha hm))⟩
  · have hp : (0 : ℝ) < midpoint := midpoint_pos
    filter_upwards [B.collar,Ioo_mem_nhds hp ha] with r h hr
    intro i x
    change F.map (D.disk i (r • x.val)) = _
    rw [← h i x]
    apply hf
    simpa [Metric.mem_ball,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1] using hr.2

theorem roundPosition (ball : CommonBall) (rel : RelativeDisk) : RoundPosition := by
  intro n hn
  obtain ⟨K,hK⟩ := ball n hn
  refine ⟨K,fun L d => ?_⟩
  obtain ⟨B⟩ := hK L d
  exact B.round rel

end TwoLink.External.Polar
