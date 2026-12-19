module

public import TwoLink.OrbitHomology
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Crossed linear maps on a free group

The derivative takes values in linear maps from the coefficient group.
This makes the splitting of the cellular boundary work for arbitrary
abelian groups without hypotheses on torsion or finite generation.
-/

@[expose] public section
noncomputable section
open Finsupp

namespace TwoLink.Algebra

variable {Q G I : Type} [Group G] [Group Q]

def Orbit.ofQuot (f : G →* Q) (hf : Function.Surjective f) : Orbit f.ker Q where
  act g q := f g * q
  one x := by simp
  mul g h x := by simp [mul_assoc]
  base := 1
  hit x := by simpa only [mul_one] using hf x
  stab g := by rw [MonoidHom.mem_ker, mul_one]

def Orbit.regular (Q : Type) [Group Q] : Orbit (⊥ : Subgroup Q) Q where
  act := (· * ·)
  one := one_mul
  mul := mul_assoc
  base := 1
  hit x := ⟨x,mul_one x⟩
  stab g := by rw [mul_one, Subgroup.mem_bot]

namespace FreeDerivative

variable {A M : Type} [AddCommGroup A] [AddCommGroup M]
  (ρ : Representation ℤ Q M)

variable (A) in
def post : Q →* MulAut (Multiplicative (A →ₗ[ℤ] M)) where
  toFun g := {
    toFun := fun L => .ofAdd (ρ g ∘ₗ L.toAdd)
    invFun := fun L => .ofAdd (ρ g⁻¹ ∘ₗ L.toAdd)
    left_inv L := by
      apply Multiplicative.toAdd.injective
      apply LinearMap.ext
      intro a
      change ρ g⁻¹ (ρ g _) = _
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    right_inv L := by
      apply Multiplicative.toAdd.injective
      apply LinearMap.ext
      intro a
      change ρ g (ρ g⁻¹ _) = _
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    map_mul' L K := by
      apply Multiplicative.toAdd.injective
      exact LinearMap.comp_add _ _ _
  }
  map_one' := by
    ext L : 1
    change Multiplicative.ofAdd (ρ 1 ∘ₗ L.toAdd) = L
    rw [map_one]
    rfl
  map_mul' g h := by
    ext L : 1
    change Multiplicative.ofAdd (ρ (g*h) ∘ₗ L.toAdd) = _
    rw [map_mul]
    rfl

variable (e : FreeGroup I ≃* Q) (z : I → A →ₗ[ℤ] M)

def lift : Q →* Multiplicative (A →ₗ[ℤ] M) ⋊[post A ρ] Q :=
  (FreeGroup.lift fun i => (⟨.ofAdd (z i), e (FreeGroup.of i)⟩ :
    Multiplicative (A →ₗ[ℤ] M) ⋊[post A ρ] Q)).comp e.symm.toMonoidHom

lemma lift_of (i : I) : lift ρ e z (e (FreeGroup.of i)) =
    ⟨.ofAdd (z i), e (FreeGroup.of i)⟩ := by
  simp only [lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, FreeGroup.lift_apply_of]

lemma lift_right (x : Q) : (lift ρ e z x).right = x := by
  have h : SemidirectProduct.rightHom.comp ((lift ρ e z).comp e.toMonoidHom) =
      e.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, lift_of]
    rfl
  obtain ⟨w,rfl⟩ := e.surjective x
  exact DFunLike.congr_fun h w

/-- The crossed homomorphism with prescribed values on a free basis. -/
def deriv (x : Q) : A →ₗ[ℤ] M := (lift ρ e z x).left.toAdd

lemma deriv_one : deriv ρ e z 1 = 0 := by
  rw [deriv, map_one]
  rfl

lemma deriv_of (i : I) : deriv ρ e z (e (FreeGroup.of i)) = z i := by
  rw [deriv, lift_of]
  rfl

lemma deriv_mul (x y : Q) :
    deriv ρ e z (x*y) = deriv ρ e z x + ρ x ∘ₗ deriv ρ e z y := by
  rw [deriv, map_mul, SemidirectProduct.mul_left, lift_right]
  rfl

end FreeDerivative
end TwoLink.Algebra
