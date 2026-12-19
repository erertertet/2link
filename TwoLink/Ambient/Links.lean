module

public import TwoLink.Reduction
public import TwoLink.Ambient.Homology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Smooth links, cylinders, and sphere classes in a general four-manifold

The ordered parametrized convention agrees with TwoLink.Basic. No condition
that a cylinder be level preserving is imposed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open Manifold
open scoped ContDiff Manifold unitInterval

/-- The ambient hypotheses for the geometric results. -/
structure ClosedFour (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] : Prop where
  hausdorff : T2Space X
  countable : SecondCountableTopology X
  compact : CompactSpace X
  smooth : IsManifold (𝓡 4) ∞ X
  simple : SimplyConnectedSpace X

structure Link (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] (m : ℕ) where
  sphere : Fin m → Sphere 2 → X
  smooth : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (sphere i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (sphere i)) (Set.range (sphere j))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}

namespace Link

def component (L : Link X m) (i : Fin m) : C(Sphere 2,X) :=
  ⟨L.sphere i, (L.smooth i).contMDiff.continuous⟩

def carrier (L : Link X m) : Set X := ⋃ i, Set.range (L.sphere i)

abbrev Exterior (L : Link X m) := ↥(L.carrierᶜ)

abbrev GroupAt (L : Link X m) (x : L.Exterior) := FundamentalGroup L.Exterior x

/-- Evaluate the fundamental class with either fixed orientation of the domain. -/
def classOf (L : Link X m) (z : H₂ (Sphere 2)) (i : Fin m) : H₂ X :=
  push 2 (L.component i) z

def Null (L : Link X m) : Prop := ∀ i z, L.classOf z i = 0

def Homologous (L K : Link X m) : Prop := ∀ i z, L.classOf z i = K.classOf z i

structure Cylinder (L K : Link X m) (i : Fin m) where
  toFun : Sphere 2 × I → X × I
  smooth : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ toFun
  bottom : ∀ x, toFun (x, 0) = (L.sphere i x, 0)
  top : ∀ x, toFun (x, 1) = (K.sphere i x, 1)
  interior : ∀ x t, t ∈ Set.Ioo (0 : I) 1 → (toFun (x,t)).2 ∈ Set.Ioo (0 : I) 1

structure Concordance (L K : Link X m) where
  sheet : ∀ i, L.Cylinder K i
  disjoint : Pairwise fun i j => Disjoint (Set.range (sheet i).toFun) (Set.range (sheet j).toFun)

def Concordant (L K : Link X m) := Nonempty (L.Concordance K)

variable {L K : Link X m} {i : Fin m}

/-- Projection gives an actual homotopy of the endpoint maps even if the
height function of the concordance has critical points. -/
def Cylinder.homotopy (A : L.Cylinder K i) :
    ContinuousMap.Homotopy (L.component i) (K.component i) where
  toFun p := (A.toFun (p.2,p.1)).1
  continuous_toFun := (A.smooth.contMDiff.continuous.comp continuous_swap).fst
  map_zero_left x := congrArg Prod.fst (A.bottom x)
  map_one_left x := congrArg Prod.fst (A.top x)

theorem Concordant.homologous (h : L.Concordant K) : L.Homologous K := by
  obtain ⟨A⟩ := h
  intro i z
  exact DFunLike.congr_fun (push_homotopy 2 (A.sheet i).homotopy) z

theorem Concordant.refl [IsManifold (𝓡 4) ∞ X] (L : Link X m) : L.Concordant L := by
  refine ⟨⟨fun i => ⟨Prod.map (L.sphere i) id, (L.smooth i).prodMap IsSmoothEmbedding.id,
    fun _ => rfl,fun _ => rfl,fun _ _ ht => ht⟩,?_⟩⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ ⟨q,hq⟩
  exact Set.disjoint_left.mp (L.disjoint hij) ⟨p.1,rfl⟩ ⟨q.1,congrArg Prod.fst hq⟩

end Link

def fromSphere (L : TwoLink m) : Link (Sphere 4) m :=
  ⟨L.component,L.smoothEmbedding,L.disjoint⟩

theorem sphere_concordant_iff (L K : TwoLink m) :
    (fromSphere L).Concordant (fromSphere K) ↔ TwoLink.Concordant L K := by
  constructor
  · rintro ⟨A⟩
    exact ⟨⟨fun i => (A.sheet i).toFun,fun i => (A.sheet i).smooth,A.disjoint,
      fun i => (A.sheet i).bottom,fun i => (A.sheet i).top,fun i => (A.sheet i).interior⟩⟩
  · rintro ⟨A⟩
    exact ⟨⟨fun i => ⟨A.cylinder i,A.smoothEmbedding i,A.bottom i,A.top i,A.interior i⟩,
      A.disjoint⟩⟩

end TwoLink.Ambient
