module

public import TwoLink.Ambient.Product
public import TwoLink.Ambient.Necessity

/-!
# Locating a surgery sphere away from the balls

Use the natural Thom square to lift a class to the ball exterior. The
H₂ term of the target group then gives a sphere there by Hopf. The
operation is performed only on a representative nullhomotopic under
the marking. General position and the normal framing are separate inputs.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open Manifold TwoLink.Algebra
open scoped ContDiff Manifold

/-- A generator for integral H₂ of the oriented domain sphere. -/
abbrev Orientation₂ := ℤ ≃+ H₂ (Sphere 2)

/-- The kernel part of Hopf's exact sequence, allowing an identification
of π₁ with an abstract group P. -/
def HopfKernel : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y)
    (P : Type) [Group P] (_ : FundamentalGroup Y y ≃* P) (o : Orientation₂),
    ∃ a : H₂ Y →+ groupHomology (Rep.trivial ℤ P ℤ) 2,
      ∀ z, a z = 0 → ∃ g : C(Sphere 2,Y), push 2 g (o 1) = z

/-- Degree-two Hurewicz for a simply connected target. -/
def HurewiczTwo : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (o : Orientation₂)
    (f : C(Sphere 2,Y)), push 2 f (o 1) = 0 →
    ∃ y, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere 2) y)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m} {V : Cobordism X} {P : Type} [Group P]
    {x : L.Exterior} {φ : L.GroupAt x →* P} {μ : Fin m → L.GroupAt x}

namespace Cobordism.Filling

/-- The H₂ and H₁ portion of the natural exact sequences for the
codimension-two ball family and its boundary. The two meridian homomorphisms
use the natural degree-one Hurewicz identification. -/
structure Handles (F : V.Filling L) (x : L.Exterior) where
  thom : H₂ V.Space →+ (Fin m → ℤ)
  link : (Fin m → ℤ) →+ Additive (Group.Abelianization (L.GroupAt x))
  outside : (Fin m → ℤ) →+
    Additive (Group.Abelianization (FundamentalGroup F.Outside (F.bottom x)))
  injective : Function.Injective link
  natural : ∀ a, Group.Abelianization.map (FundamentalGroup.map F.bottom x)
    (link a).toMul = (outside a).toMul
  zero : ∀ z, outside (thom z) = 0
  exact₂ : ∀ z, thom z = 0 → ∃ u, push 2 F.inclusion u = z

variable {F : V.Filling L}

theorem inclusion_surjective (t : Target μ φ) (hμ : AbelianBasis μ) (h : F.Marked φ)
    (d : F.Handles x) : Function.Surjective (push 2 F.inclusion) := by
  obtain ⟨e,he⟩ := h
  have inj : Function.Injective (Group.Abelianization.map φ) := ((basis_comp _ hμ).mp t.basis).1
  rw [← he,← Group.Abelianization.map_comp] at inj
  intro z
  apply d.exact₂
  apply d.injective
  apply Additive.toMul.injective
  apply inj
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,d.natural,d.natural,d.zero,map_zero d.outside]

/-- A two-sphere embedded in the interior of the actual complement. -/
structure Embedded (F : V.Filling L) where
  map : C(Sphere 2,F.Outside)
  smooth : IsSmoothEmbedding (𝓡 2) (𝓡 5) ∞ (fun p => (map p).val.val)
  inside : ∀ p, (map p).val.val ∈ _root_.interior V.region

/-- A full product tube around an embedded sphere, disjoint from the balls. -/
structure Tube (s : F.Embedded) where
  map : Sphere 2 × E 3 → V.Y
  smooth : IsSmoothEmbedding ((𝓡 2).prod (𝓡 3)) (𝓡 5) ∞ map
  core : ∀ p, map (p,0) = (s.map p).val.val
  inside : ∀ p, map p ∈ _root_.interior V.region
  avoids : ∀ p i, ∀ u ∈ Metric.closedBall (0 : E 3) 1, F.disk i u ≠ map p

def GeneralPosition (F : V.Filling L) : Prop :=
  ∀ g : C(Sphere 2,F.Outside), ∃ s : F.Embedded, ContinuousMap.Homotopic s.map g

/-- The normal-bundle consequence of w₂(V) = f* w₂(X), restricted to
the spheres on which it is used. This property is part of the marking
that must be maintained by the geometric surgery construction. -/
def Framable (F : V.Filling L) : Prop :=
  ∀ s : F.Embedded, (∃ y, ContinuousMap.Homotopic (V.mark.comp (F.inclusion.comp s.map))
    (ContinuousMap.const (Sphere 2) y)) → Nonempty (Tube s)

/-- The based marking and H₂(P) = 0 are used before any sphere surgery. -/
theorem represent [SimplyConnectedSpace X] (o : Orientation₂) (hopf : HopfKernel)
    (hur : HurewiczTwo) (t : Target μ φ) (hμ : AbelianBasis μ)
    (h : F.Marked φ) (d : F.Handles x) [PathConnectedSpace F.Outside]
    (gp : F.GeneralPosition) (fr : F.Framable) (z : H₂ V.Space)
    (hz : push 2 V.mark z = 0) :
    ∃ s : F.Embedded, Nonempty (Tube s) ∧ push 2 (F.inclusion.comp s.map) (o 1) = z ∧
      ∃ y, ContinuousMap.Homotopic (V.mark.comp (F.inclusion.comp s.map))
        (ContinuousMap.const (Sphere 2) y) := by
  obtain ⟨u,hu⟩ := inclusion_surjective t hμ h d z
  obtain ⟨e,_⟩ := h
  obtain ⟨a,ha⟩ := hopf _ _ _ e o
  obtain ⟨g,hg⟩ := ha u (t.h₂.elim _ _)
  obtain ⟨s,⟨hs⟩⟩ := gp g
  have he : push 2 (F.inclusion.comp s.map) (o 1) = z := by
    rw [push_comp,push_homotopy 2 hs,hg,hu]
  have ht := hur X o (V.mark.comp (F.inclusion.comp s.map))
    (by rw [push_comp,he,hz])
  exact ⟨s,fr s ht,he,ht⟩

end Cobordism.Filling
end TwoLink.Ambient
