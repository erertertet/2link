module

public import TwoLink.External.CurvePush
public import TwoLink.External.SpinRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Dehn twists of a parametrized annulus

Angles are measured in full turns. A profile is constant at zero on
one end of the cylinder and at the specified signed turn on the other.
No monotonicity condition is needed in the definition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Real

def rotate (r : ℝ) (x : Sphere 1) : Sphere 1 :=
  Spin.vector (Circle.exp (2 * π * r) * Spin.phase x)

@[simp] lemma phase_rotate (r : ℝ) (x : Sphere 1) :
    Spin.phase (rotate r x) = Circle.exp (2 * π * r) * Spin.phase x :=
  Spin.phase_vector _

@[simp] lemma rotate_zero (x : Sphere 1) : rotate 0 x = x := by
  simp [rotate,Spin.vector_phase]

lemma rotate_add (r s : ℝ) (x : Sphere 1) : rotate (r+s) x = rotate r (rotate s x) := by
  unfold rotate
  rw [Spin.phase_vector,mul_add,Circle.exp_add,mul_assoc]

@[simp] lemma rotate_one (x : Sphere 1) : rotate 1 x = x := by
  have h : Circle.exp (2*π) = 1 := by simp
  simp [rotate,h,Spin.vector_phase]

@[simp] lemma rotate_neg_one (x : Sphere 1) : rotate (-1) x = x := by
  have h := rotate_add (-1) 1 x
  simpa using h.symm

@[simp] lemma rotate_neg (r : ℝ) (x : Sphere 1) : rotate (-r) (rotate r x) = x := by
  rw [← rotate_add,neg_add_cancel,rotate_zero]

@[simp] lemma rotate_neg' (r : ℝ) (x : Sphere 1) : rotate r (rotate (-r) x) = x := by
  rw [← rotate_add,add_neg_cancel,rotate_zero]

structure Profile (s : ℝ) (ρ : ℝ → ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  smooth : ContDiff ℝ ∞ ρ
  ends : ∃ l r : ℝ, l < r ∧ (∀ t ≤ l, ρ t = 0) ∧ ∀ t ≥ r, ρ t = s

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]

def Tube.Dehn (Z : Tube X) (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X) (s : ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, Profile s ρ ∧
    (∀ x t, D (Z.map (x,t)) = Z.map (rotate (ρ t) x,t)) ∧
    ∀ p ∉ range Z.map, D p = p

end TwoLink.External.Curve
