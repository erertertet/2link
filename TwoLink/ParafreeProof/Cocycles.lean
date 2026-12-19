module

public import TwoLink.PrimeQuotient
public import Mathlib.Algebra.Field.ZMod

/-!
# Crossed homomorphisms for finite p-actions

Tursunbaev–Ignatev, Lemma 3.1. We work with any marked group inducing
bijections on homomorphisms to finite p-groups. The representation and
the prescribed values on the marked basis are arbitrary.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {p : ℕ} {W Q M X : Type} [Group W] [Group Q]

namespace Cocycle

variable [AddCommGroup M] [Module (ZMod p) M]

/-- Express the linear action in the multiplicative notation used by
the semidirect product. -/
def action (T : Representation (ZMod p) Q M) : Q →* MulAut (Multiplicative M) where
  toFun q := {
    toFun m := .ofAdd (T q m.toAdd)
    invFun m := .ofAdd (T q⁻¹ m.toAdd)
    left_inv m := by
      change Multiplicative.ofAdd (T q⁻¹ (T q _)) = _
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
      rfl
    right_inv m := by
      change Multiplicative.ofAdd (T q (T q⁻¹ _)) = _
      rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
      rfl
    map_mul' m n := by
      apply Multiplicative.toAdd.injective
      exact map_add (T q) _ _
  }
  map_one' := by
    ext m : 1
    change Multiplicative.ofAdd (T 1 _) = _
    rw [map_one]
    rfl
  map_mul' g h := by
    ext m : 1
    change Multiplicative.ofAdd (T (g*h) _) = _
    rw [map_mul]
    rfl

theorem pgroup (T : Representation (ZMod p) Q M) [Finite Q]
    [Fact p.Prime] [Module.Finite (ZMod p) M] (hQ : IsPGroup p Q) :
    IsPGroup p (Multiplicative M ⋊[action T] Q) := by
  let _ := Fintype.ofFinite Q
  have := Module.finite_of_finite (ZMod p) (M := M)
  let _ := Fintype.ofFinite M
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hQ
  refine IsPGroup.of_card (n := Module.finrank (ZMod p) M + n) ?_
  rw [SemidirectProduct.card,Nat.card_congr (Multiplicative.toAdd (α := M)),
    Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,hn,pow_add]

end Cocycle

/-- Every prescribed function on the marked basis extends uniquely
to a crossed homomorphism into the given finite-dimensional module. -/
theorem lemma_3_1 [Fact p.Prime] {x : X → W} (cmp : PComparison p (FreeGroup.lift x))
    [Finite Q] (hQ : IsPGroup p Q) (q : W →* Q)
    [AddCommGroup M] [Module (ZMod p) M] [Module.Finite (ZMod p) M]
    (T : Representation (ZMod p) Q M) (a : X → M) :
    ∃! δ : W → M, (∀ i, δ (x i) = a i) ∧
      ∀ u v, δ (u*v) = δ u + T (q u) (δ v) := by
  have := Module.finite_of_finite (ZMod p) (M := M)
  have : Finite (Multiplicative M ⋊[Cocycle.action T] Q) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let m (i : X) : Multiplicative M ⋊[Cocycle.action T] Q := ⟨.ofAdd (a i),q (x i)⟩
  have h := cmp _ (Cocycle.pgroup T hQ)
  obtain ⟨d,hd⟩ := h.2 (FreeGroup.lift m)
  have hx (i : X) : d (x i) = m i := by
    simpa only [MonoidHom.comp_apply,FreeGroup.lift_apply_of] using
      DFunLike.congr_fun hd (FreeGroup.of i)
  have eqn : SemidirectProduct.rightHom.comp d = q := by
    apply (cmp _ hQ).1
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hx]
    rfl
  refine ⟨fun w => (d w).left.toAdd,⟨fun i => ?_,fun u v => ?_⟩,?_⟩
  · dsimp only
    rw [hx]
    rfl
  · dsimp only
    rw [map_mul,SemidirectProduct.mul_left,
      show (d u).right = q u from DFunLike.congr_fun eqn u]
    rfl
  · rintro δ ⟨hx',hd'⟩
    let b : W →* Multiplicative M ⋊[Cocycle.action T] Q :=
      MonoidHom.mk' (fun w => ⟨.ofAdd (δ w),q w⟩) (fun u v =>
        SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hd' u v)) (map_mul q u v))
    have he : b = d := by
      apply h.1
      apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hx]
      exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hx' i)) rfl
    rw [← he]
    rfl

/-- Regular module with the indexing chosen to read increments on the right. -/
def Cocycle.regular (p : ℕ) (Q : Type) [Group Q] :
    Representation (ZMod p) Q (Q → ZMod p) where
  toFun g := LinearMap.funLeft _ _ (fun a => a*g)
  map_one' := by
    ext a b
    simp
  map_mul' g h := by
    ext a b
    change a (b*(g*h)) = a (b*g*h)
    rw [mul_assoc]

end TwoLink.Algebra
