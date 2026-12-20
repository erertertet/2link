module

public import TwoLink.External.MeridianRegular
public import TwoLink.External.EngulfConclusion

/-!
# Abstract domains for the compact meridian fibres

Each domain has a prescribed spherical boundary and may have closed
components. Parametrizing all the domains by balls is sufficient for
slicing. The ambient map supplies the exterior marking automatically.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Function Ambient Filter Metric Manifold Topology
open scoped Topology Manifold ContDiff

abbrev RimModel := (𝓡 2).prod 𝓘(ℝ,ℝ)

structure FibreBody where
  X : Type
  [top : TopologicalSpace X]
  [charts : ChartedSpace (E 3) X]
  hausdorff : T2Space X
  countable : SecondCountableTopology X
  manifold : IsManifold (𝓡 3) ∞ X
  K : Set X
  compact : IsCompact K
  c : Sphere 2 × ℝ → X
  smooth : ∀ x : Sphere 2, ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContMDiffAt RimModel (𝓡 3) ∞ c z
  boundary : frontier K = range (fun x => c (x,0))
  side : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, c (x,t) ∈ K ↔ 0 ≤ t

attribute [instance] FibreBody.top FibreBody.charts
attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

namespace FibreBody

variable (B : FibreBody)

lemma rim_mem (x : Sphere 2) : B.c (x,0) ∈ B.K :=
  (B.side.self_of_nhds x).mpr le_rfl

lemma rim_frontier (x : Sphere 2) : B.c (x,0) ∈ frontier B.K := by
  rw [B.boundary]
  exact ⟨x,rfl⟩

structure Ball (B : FibreBody) where
  f : E 3 → B.X
  smooth : ∀ x ∈ closedBall (0:E 3) 1, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x
  immersion : ∀ x ∈ closedBall (0:E 3) 1, Injective (mfderiv (𝓡 3) (𝓡 3) f x)
  inj : InjOn f (closedBall 0 1)
  image : f '' closedBall 0 1 = B.K
  interior : MapsTo f (ball 0 1) (interior B.K)
  rim : ∀ᶠ r in 𝓝 (1:ℝ), r ≤ 1 → ∀ x : Sphere 2, f (r • x.val) = B.c (x,1-r)

lemma Ball.into (T : B.Ball) : MapsTo T.f (closedBall 0 1) B.K :=
  mapsTo_iff_image_subset.mpr T.image.le

end FibreBody

namespace Meridian.Trace.State

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}

structure Sheet (S : M.State) (i : Fin m) (B : FibreBody) where
  e : B.X → S.V.Y
  smooth : ∀ x ∈ B.K, ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 5) ∞ e y
  immersion : ∀ x ∈ B.K, Injective (mfderiv (𝓡 3) (𝓡 5) e x)
  inj : InjOn e B.K
  image : e '' B.K = S.V.region ∩ S.fibre i
  interior : MapsTo e (interior B.K) (interior S.V.region)
  rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, e (B.c (x,t)) = S.V.incoming.c (L.component i x,t)

namespace Sheet

variable {B : FibreBody} (A : S.Sheet i B)

lemma into : MapsTo A.e B.K (S.V.region ∩ S.fibre i) :=
  mapsTo_iff_image_subset.mpr A.image.le

lemma membrane (x : Sphere 2) :
    A.e (B.c (x,0)) = S.V.incoming.c (L.component i x,0) := A.rim.self_of_nhds x

lemma map_rim (T : B.Ball) : ∀ᶠ r in 𝓝 (1:ℝ), r ≤ 1 → ∀ x : Sphere 2,
    A.e (T.f (r • x.val)) = S.V.incoming.c (L.component i x,1-r) := by
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 1-r) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := 1)).tendsto
  filter_upwards [T.rim,ht.eventually A.rim] with r hr hr' h x
  rw [hr h,hr']

end Sheet

variable (S)

theorem balls {B : Fin m → FibreBody} (A : ∀ i, S.Sheet i (B i)) (T : ∀ i, (B i).Ball) :
    Nonempty (InitialFilling L) := by
  let f (i : Fin m) := (A i).e ∘ (T i).f
  have he (i) : f i '' closedBall 0 1 = S.V.region ∩ S.fibre i := by
    rw [show f i = (A i).e ∘ (T i).f from rfl,image_comp,(T i).image,(A i).image]
  have hc : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i, r ≤ 1 → ∀ x : Sphere 2,
      f i (r • x.val) = S.V.incoming.c (L.component i x,1-r) :=
    eventually_all.mpr fun i => (A i).map_rim (T i)
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp hc
  let a := max (1/2) (1-d/2)
  have ha : 0 < a := lt_max_of_lt_left (by norm_num)
  have hb : a < 1 := max_lt (by norm_num) (by linarith)
  have h₀ (i) (x : E 3) (hx : x ∈ closedBall 0 1) :=
    ((A i).smooth _ ((T i).into _ hx)).self_of_nhds
  apply S.finish (⟨f,?_,?_,?_,?_,?_,?_,?_⟩ : S.V.Filling (fromSphere L))
  · exact fun i => (he i).ge
  · exact fun i x hx => (h₀ i x hx).comp x ((T i).smooth x hx)
  · intro i x hx
    rw [show f i = (A i).e ∘ (T i).f from rfl,mfderiv_comp x
      ((h₀ i x hx).mdifferentiableAt (by simp))
      (((T i).smooth x hx).mdifferentiableAt (by simp))]
    exact ((A i).immersion _ ((T i).into _ hx)).comp ((T i).immersion x hx)
  · exact fun i => (A i).inj.comp (T i).inj (T i).into
  · intro i j hij
    rw [he,he]
    exact (S.disjoint hij).mono inter_subset_right inter_subset_right
  · exact fun i => mapsTo_iff_image_subset.mpr ((he i).le.trans inter_subset_left)
  · exact fun i => (A i).interior.comp (T i).interior
  refine ⟨a,ha,hb,?_⟩
  intro i x r hr
  have h : 1-d/2 ≤ r := (le_max_right _ _).trans hr.1
  have hn : r ∈ ball (1:ℝ) d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hr.2]
  exact hδ hn i hr.2 x

theorem slice_of_balls {B : Fin m → FibreBody} (A : ∀ i, S.Sheet i (B i))
    (T : ∀ i, (B i).Ball) (hm : 2 ≤ m) : SmoothlySlice L := by
  obtain ⟨v⟩ := S.balls A T
  exact v.smoothlySlice hm

end Meridian.Trace.State
end TwoLink.External
