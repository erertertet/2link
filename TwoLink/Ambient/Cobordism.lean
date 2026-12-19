module

public import TwoLink.Ambient.Balls
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Marked smooth five-dimensional cobordisms

Use the collar completion Y so that derivatives at the boundary are ordinary
manifold derivatives. The actual cobordism is the compact domain region.
Both collars parametrize open neighborhoods in Y.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open Manifold
open scoped ContDiff Manifold unitInterval

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}

/-- An end with an inward collar, extended across its boundary. -/
structure EndCollar (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] (V : Set Y) where
  c : X × ℝ → Y
  smooth : IsSmoothEmbedding ((𝓡 4).prod (𝓘(ℝ, ℝ))) (𝓡 5) ∞ c
  inside : ∀ x t, c (x,t) ∈ V ↔ 0 ≤ t

def EndCollar.endMap {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    {V : Set Y} (c : EndCollar X V) : C(X,↥V) where
  toFun x := ⟨c.c (x,0),(c.inside x 0).mpr le_rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact c.smooth.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)

/-- A simply connected compact smooth cobordism with two fixed end
parametrizations and a map to X restricting to the identity on each. -/
structure Cobordism (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] where
  Y : Type
  [top : TopologicalSpace Y]
  [atlas : ChartedSpace (E 5) Y]
  hausdorff : T2Space Y
  countable : SecondCountableTopology Y
  smooth : IsManifold (𝓡 5) ∞ Y
  region : Set Y
  compact : IsCompact region
  simple : SimplyConnectedSpace (↥region)
  incoming : EndCollar X region
  outgoing : EndCollar X region
  separate : Disjoint (Set.range incoming.c) (Set.range outgoing.c)
  boundary : frontier region = Set.range (fun x => incoming.c (x,0)) ∪
    Set.range (fun x => outgoing.c (x,0))
  mark : C(↥region,X)
  left : ∀ x, mark (incoming.endMap x) = x
  right : ∀ x, mark (outgoing.endMap x) = x

attribute [instance] Cobordism.top Cobordism.atlas

namespace Cobordism

abbrev Space (V : Cobordism X) := ↥V.region

/-- A relative product identification, with a smooth extension on the
completion. Only its derivative, collar and restriction to V are used. -/
structure Product (V : Cobordism X) where
  homeo : V.Space ≃ₜ X × I
  coord : V.Y → X × ℝ
  agrees : ∀ p : V.Space, coord p.val = ((homeo p).1,((homeo p).2 : ℝ))
  smooth : ∀ y ∈ V.region, ContMDiffAt (𝓡 5) ((𝓡 4).prod (𝓘(ℝ, ℝ))) ∞ coord y
  immersion : ∀ y ∈ V.region, Function.Injective
    (mfderiv (𝓡 5) ((𝓡 4).prod (𝓘(ℝ, ℝ))) coord y)
  bottom : ∀ x, homeo (V.incoming.endMap x) = (x,0)
  top : ∀ x, homeo (V.outgoing.endMap x) = (x,1)
  collar : ∃ d : ℝ, 0 < d ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) d →
    coord (V.incoming.c (x,t)) = (x,t)

/-- A link already bounds disjoint balls in V. The distinction between V
and X × I is essential in dimension five. -/
structure Filling (V : Cobordism X) (L : Link X m) where
  disk : Fin m → E 3 → V.Y
  smooth : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1,
    ContMDiffAt (𝓡 3) (𝓡 5) ∞ (disk i) x
  immersion : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1,
    Function.Injective (mfderiv (𝓡 3) (𝓡 5) (disk i) x)
  inj : ∀ i, Set.InjOn (disk i) (Metric.closedBall 0 1)
  disjoint : Pairwise fun i j => Disjoint (disk i '' Metric.closedBall 0 1)
    (disk j '' Metric.closedBall 0 1)
  into : ∀ i, Set.MapsTo (disk i) (Metric.closedBall 0 1) V.region
  interior : ∀ i, Set.MapsTo (disk i) (Metric.ball 0 1) (interior V.region)
  collar : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i (x : Sphere 2) (r : ℝ), r ∈ Set.Icc a 1 →
    disk i (r • (x : E 3)) = V.incoming.c (L.sphere i x, 1-r)

variable {V : Cobordism X} {L : Link X m}

namespace Filling

variable (F : V.Filling L)

theorem boundary (i : Fin m) (x : Sphere 2) :
    F.disk i x = V.incoming.c (L.sphere i x,0) := by
  obtain ⟨a,_,ha,h⟩ := F.collar
  simpa only [one_smul,sub_self] using h i x 1 ⟨ha.le,le_rfl⟩

theorem boundary_point (i : Fin m) {u : E 3} (hu : u ∈ Metric.closedBall 0 1)
    (hb : F.disk i u ∈ frontier V.region) :
    ∃ x : Sphere 2, F.disk i u = V.incoming.c (L.sphere i x,0) := by
  have he : dist u 0 = 1 := by
    apply (Metric.mem_closedBall.mp hu).eq_of_not_lt
    intro h
    exact hb.2 (F.interior i (Metric.mem_ball.mpr h))
  exact ⟨⟨u,Metric.mem_sphere.mpr he⟩,F.boundary i ⟨u,Metric.mem_sphere.mpr he⟩⟩

abbrev Outside := {p : V.Space // ∀ i, ∀ u ∈ Metric.closedBall (0 : E 3) 1, F.disk i u ≠ p.val}

def inclusion : C(F.Outside,V.Space) := ⟨Subtype.val,continuous_subtypeVal⟩

def bottom : C(L.Exterior,F.Outside) where
  toFun x := ⟨V.incoming.endMap x.val,by
    intro i u hu he
    have h : F.disk i u ∈ frontier V.region := by
      rw [V.boundary,he]
      exact Or.inl ⟨x.val,rfl⟩
    obtain ⟨p,hp⟩ := F.boundary_point i hu h
    have key : (L.sphere i p,(0 : ℝ)) = (x.val,0) :=
      V.incoming.smooth.isEmbedding.injective (hp.symm.trans he)
    exact x.property (Set.mem_iUnion.mpr ⟨i,⟨p,congrArg Prod.fst key⟩⟩)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact V.incoming.endMap.continuous.comp continuous_subtypeVal

/-- Fundamental group marking, with basepoint transported from the
specified point of the original link exterior. -/
def Marked {x : L.Exterior} {P : Type} [Group P] (φ : L.GroupAt x →* P) : Prop :=
  ∃ e : FundamentalGroup F.Outside (F.bottom x) ≃* P,
    e.toMonoidHom.comp (FundamentalGroup.map F.bottom x) = φ

end Filling
end Cobordism
end TwoLink.Ambient
