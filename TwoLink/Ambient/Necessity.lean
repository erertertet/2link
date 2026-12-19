module

public import TwoLink.Ambient.Balls
public import TwoLink.Ambient.Targets

/-!
# Theorem C, necessity

The upper level is a section of projection. We use this to chase the Thom
sequence in degrees one and two. In particular, the link group itself
need not have vanishing H₂ and the bottom inclusion need not be surjective
on fundamental groups.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra
open scoped unitInterval

/-- The consequence of the Hopf exact sequence used here. Functoriality
annihilates the image of every simply connected source. -/
def Hopf : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    ∃ h : H₂ X →+ groupHomology (Rep.trivial ℤ (FundamentalGroup X x) ℤ) 2,
      Function.Surjective h ∧
      ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (f : C(Y,X)) (z : H₂ Y),
        h (push 2 f z) = 0

/-- Naturality of the Hurewicz isomorphism in degree one. -/
def HurewiczOne : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X,Y)) (x : X),
      Function.Bijective (push 1 f) →
      Function.Bijective (Group.Abelianization.map (FundamentalGroup.map f x))

/-- The closed three-ball used in the normal circle transfer. -/
abbrev D₃ := ↥(Metric.closedBall (0 : E 3) 1)

def shrink : ContinuousMap.Homotopy (ContinuousMap.const D₃ (⟨0,by simp⟩ : D₃))
    (ContinuousMap.id D₃) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : E 3),by
    have h : ‖(p.2 : E 3)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
    exact (mul_le_mul_of_nonneg_right p.1.property.2 (norm_nonneg _)).trans (by rwa [one_mul])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.subtypeVal.smul continuous_snd.subtypeVal
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

theorem ball_H₁ (x : H 1 D₃) : x = 0 := by
  have hp : Subsingleton (H 1 Unit) := ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide))
  let p := ContinuousMap.const D₃ ()
  let q := ContinuousMap.const Unit (⟨0,by simp⟩ : D₃)
  have he : push 1 (q.comp p) = push 1 (ContinuousMap.id D₃) := push_homotopy 1 shrink
  calc
    x = push 1 (ContinuousMap.id D₃) x := (push_id 1 x).symm
    _ = 0 := by rw [← he,push_comp,show push 1 p x = 0 from hp.elim _ _,map_zero]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m}

/-- The indicated portion of the natural Thom sequences. Projection
identifies H₂(X × I) with H₂(X). The first relative map takes a family
of loops in the balls to its normal circle bundles. -/
structure BallThom (B : L.Balls) where
  link : PathConnectedSpace L.Exterior
  balls : PathConnectedSpace B.Exterior
  tube : (Fin m → H 1 D₃) →+ H₂ B.Exterior
  exact₂ : ∀ z, push 2 B.project z = 0 → ∃ a, tube a = z
  intersect : H₂ X →+ (Fin m → ℤ)
  zero : ∀ z, intersect (push 2 B.project z) = 0
  lower : (Fin m → ℤ) →+ H 1 L.Exterior
  upper : (Fin m → ℤ) →+ H 1 B.Exterior
  square : ∀ a, push 1 B.bottom (lower a) = upper a
  exact₁ : ∀ a, upper a = 0 → ∃ z, intersect z = a
  onto₀ : Function.Surjective lower
  onto₁ : Function.Surjective upper

namespace BallThom

variable {B : L.Balls} (D : BallThom B)

include D in
theorem projection_iso : Function.Bijective (push 2 B.project) := by
  refine ⟨?_,fun x => ⟨_,B.split 2 x⟩⟩
  intro x y he
  obtain ⟨a,ha⟩ := D.exact₂ (x-y) (by rw [map_sub,he,sub_self])
  have e : a = 0 := funext fun i => ball_H₁ (a i)
  exact sub_eq_zero.mp (ha.symm.trans (by rw [e,map_zero]))

theorem upper_injective : Function.Injective D.upper := by
  intro x y he
  obtain ⟨z,hz⟩ := D.exact₁ (x-y) (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp (hz.symm.trans (by rw [← B.split 2 z, D.zero]))

include D in
theorem bottom_H₁ : Function.Bijective (push 1 B.bottom) := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := D.onto₀ x
    obtain ⟨b,rfl⟩ := D.onto₀ y
    rw [D.square,D.square] at he
    exact congrArg D.lower (D.upper_injective he)
  · intro y
    obtain ⟨a,rfl⟩ := D.onto₁ y
    exact ⟨_,D.square a⟩

include D in
theorem group_H₂ (hopf : Hopf) [SimplyConnectedSpace X] (x : B.Exterior) :
    H2Zero (B.GroupAt x) := by
  let _ := D.balls
  obtain ⟨h,hs,hz⟩ := hopf _ x
  have zero (z : H₂ B.Exterior) : h z = 0 := by
    have e : push 2 B.top (push 2 B.project z) = z :=
      D.projection_iso.1 (B.split 2 _)
    exact e ▸ hz X B.top (push 2 B.project z)
  constructor
  intro a b
  obtain ⟨u,rfl⟩ := hs a
  obtain ⟨v,rfl⟩ := hs b
  exact (zero u).trans (zero v).symm

include D in
theorem test (hopf : Hopf) (hur : HurewiczOne) [SimplyConnectedSpace X]
    {x : L.Exterior} {μ : Fin m → L.GroupAt x} (hμ : AbelianBasis μ) : NilTest μ := by
  let _ := D.link
  let _ := D.balls
  exact test_of_target hμ (B.inclusion x)
    ((basis_comp _ hμ).mpr (hur _ _ B.bottom x D.bottom_H₁)) (D.group_H₂ hopf _)

end BallThom

/-- The forward implication has no parafree, bordism or surgery input. -/
theorem Link.Slice.nilTest (h : L.Slice) (hopf : Hopf) (hur : HurewiczOne)
    [SimplyConnectedSpace X] (thom : ∀ B : L.Balls, Nonempty (BallThom B))
    {x : L.Exterior} {μ : Fin m → L.GroupAt x} (hμ : AbelianBasis μ) : NilTest μ := by
  obtain ⟨B⟩ := h
  obtain ⟨D⟩ := thom B
  exact D.test hopf hur hμ

end TwoLink.Ambient
