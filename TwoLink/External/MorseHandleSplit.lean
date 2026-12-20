module

public import TwoLink.External.MorseHandleExtreme

/-!
# Splitting the spherical component of an extreme crossing
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a b d : ℝ} {S : Set X}

structure Split (A : Level n f a) (B : Level n f b) (S : Set X) (d : ℝ) where
  empty : Face 0 (n+1) A S d
  sphere : Face (n+1) 0 B S d
  go : X → X
  back : X → X
  level : ∀ x ∈ S, f x = a → f (go x) = b
  side : ∀ x ∈ S, f x = a → go x ∈ S
  smooth : ∀ x ∈ S, f x = a → ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ go x
  back_level : ∀ x ∈ S, f x = b → f (back x) = a
  back_side : ∀ x ∈ S, f x = b → back x ∈ S
  back_smooth : ∀ x ∈ S, f x = b → ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ back x
  left : ∀ x ∈ S, f x = a → back (go x) = x
  right : ∀ x ∈ S, f x = b → go (back x) = x

namespace Split

variable {A : Level n f a} {B : Level n f b} (D : Split A B S d)

def advance (x : A.Space) : B.Space :=
  B.point (D.go (A.incl x)) (D.level _ (D.empty.empty_face x) (A.height _))

lemma advance_side (x : A.Space) : B.incl (D.advance x) ∈ S :=
  D.side _ (D.empty.empty_face x) (A.height _)

open Classical in
def inverse (y : B.Space) : A.Space ⊕ Sphere n :=
  if h : B.incl y ∈ S then Sum.inl (A.point (D.back (B.incl y)) (D.back_level _ h (B.height _)))
  else Sum.inr (D.sphere.sphereInv y)

def equiv : A.Space ⊕ Sphere n ≃ B.Space where
  toFun := Sum.elim D.advance D.sphere.sphereMap
  invFun := D.inverse
  left_inv z := by
    rcases z with x|x
    · rw [Sum.elim_inl,inverse,dite_eq_left (D.advance_side x)]
      apply congrArg Sum.inl
      apply A.injective
      exact D.left _ (D.empty.empty_face x) (A.height _)
    rw [Sum.elim_inr,inverse,dite_eq_right (D.sphere.sphere_not_mem x),D.sphere.sphere_left]
  right_inv y := by
    by_cases h : B.incl y ∈ S
    · simp only [inverse,dite_eq_left h,Sum.elim_inl]
      exact B.injective (D.right _ h (B.height y))
    simp only [inverse,dite_eq_right h,Sum.elim_inr,D.sphere.sphere_right h]

variable [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X]

def diffeo : (A.Space ⊕ Sphere n) ≃ₘ⟮𝓡 n,𝓡 n⟯ B.Space where
  toEquiv := D.equiv
  contMDiff_toFun := by
    apply ContMDiff.sumElim _ D.sphere.sphere_smooth
    intro x
    apply B.lift_smooth
    exact (D.smooth _ (D.empty.empty_face x) (A.height x)).comp x (A.incl_smooth x)
  contMDiff_invFun := by
    intro y
    change ContMDiffAt (𝓡 n) (𝓡 n) ∞ D.inverse y
    by_cases h : B.incl y ∈ S
    · let U : TopologicalSpace.Opens B.Space := ⟨B.incl ⁻¹' S,D.sphere.ext_open⟩
      let r (z : U) := A.point (D.back (B.incl z.val))
        (D.back_level _ z.property (B.height _))
      apply (contMDiffAt_subtype_iff (f := D.inverse) (x := (⟨y,h⟩ : U))).mp
      have he : (fun z : U => D.inverse z.val) = Sum.inl ∘ r := by
        funext z
        exact dite_eq_left (show B.incl z.val ∈ S from z.property)
      rw [he]
      apply (ContMDiff.inl _).comp
      apply A.lift_smooth
      exact (D.back_smooth _ h (B.height y)).comp (⟨y,h⟩ : U)
        (f := fun z : U => B.incl z.val)
        ((B.incl_smooth y).comp (⟨y,h⟩ : U) (f := fun z : U => z.val) (contMDiff_subtypeVal _))
    have he : D.inverse =ᶠ[𝓝 y] Sum.inr ∘ D.sphere.sphereInv := by
      filter_upwards [(D.sphere.closed.isOpen_compl.preimage B.continuous).eventually_mem h]
        with z hz
      exact dite_eq_right (show B.incl z ∉ S from hz)
    exact ((ContMDiff.inr _).comp y (D.sphere.sphereInv_smooth h)).congr_of_eventuallyEq he

end Split

end TwoLink.External.Morse
