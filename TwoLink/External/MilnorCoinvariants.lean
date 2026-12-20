module

public import TwoLink.External.MilnorResolution

/-!
# Coinvariants are the singular chains of the quotient

The two maps are induced by projection and by choosing one lift of each
simplex. Any choice gives the same element in coinvariants. In particular,
no compatibility of the choices on the faces is needed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Singular CategoryTheory Representation
open scoped TensorProduct

variable {P : Type} [Group P] {n : ℕ}

abbrev coeff (P : Type) [Group P] := Rep.trivial ℤ P ℤ

abbrev orbitFunctor (P : Type) [Group P] := (Rep.coinvariantsTensor ℤ P).obj (coeff P)

abbrev Orbit (P : Type) [Group P] (n : ℕ) := (orbitFunctor P).obj (chains P n)

abbrev tprod (P : Type) [Group P] (n : ℕ) := (coeff P).ρ.tprod (chains P n).ρ

def emit (n : ℕ) : Chain n (Total P) →+ Orbit P n :=
  (Rep.coinvariantsTensorMk (coeff P) (chains P n) (1 : ℤ)).toAddMonoidHom

theorem emit_eq (x : Chain n (Total P)) :
    emit n x = Coinvariants.mk (tprod P n) ((1 : ℤ) ⊗ₜ[ℤ] x) := rfl

theorem emit_onto (n : ℕ) : Function.Surjective (emit (P := P) n) := by
  intro u
  obtain ⟨z,rfl⟩ := Coinvariants.mk_surjective (tprod P n) u
  let e := TensorProduct.lid ℤ (Chain n (Total P))
  refine ⟨e z,?_⟩
  exact congrArg (Coinvariants.mk (tprod P n)) (e.symm_apply_apply z)

theorem emit_act (x : Chain n (Total P)) (g : P) : emit n (push n (act g) x) = emit n x :=
  (Coinvariants.mk_inv_tmul (coeff P).ρ (chains P n).ρ 1 x g).symm

def chooseChain (n : ℕ) : Chain n (Base P) →+ Chain n (Total P) :=
  Singular.lift fun σ => single (up σ)

theorem proj_choose (x : Chain n (Base P)) : push n proj (chooseChain n x) = x := by
  have h : (push n proj).comp (chooseChain (P := P) n) = AddMonoidHom.id _ := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,chooseChain,lift_single,push_single,proj_up]
    rfl
  exact DFunLike.congr_fun h x

theorem choose_proj (x : Chain n (Total P)) : emit n (chooseChain n (push n proj x)) = emit n x := by
  have h : (emit n).comp ((chooseChain n).comp (push n proj)) = emit (P := P) n := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,push_single,chooseChain,lift_single,
      ← emit_act _ (translate σ),push_single,translate_spec]
  exact DFunLike.congr_fun h x

def descend (n : ℕ) : Orbit P n →ₗ[ℤ] Chain n (Base P) :=
  Coinvariants.lift (tprod P n)
    ((linear (push n proj)).comp (TensorProduct.lid ℤ (Chain n (Total P))).toLinearMap) (by
      intro g
      apply TensorProduct.ext'
      intro r x
      change push n proj (TensorProduct.lid ℤ _ (r ⊗ₜ[ℤ] push n (act g) x)) =
        push n proj (TensorProduct.lid ℤ _ (r ⊗ₜ[ℤ] x))
      rw [TensorProduct.lid_tmul,TensorProduct.lid_tmul,map_zsmul,map_zsmul,
        ← push_comp,proj_act])

theorem descend_emit (x : Chain n (Total P)) : descend n (emit n x) = push n proj x := by
  change push n proj (TensorProduct.lid ℤ _ ((1 : ℤ) ⊗ₜ[ℤ] x)) = _
  rw [TensorProduct.lid_tmul,one_smul]

def orbitEquiv (P : Type) [Group P] (n : ℕ) : Orbit P n ≃+ Chain n (Base P) where
  toFun := descend n
  invFun := (emit n).comp (chooseChain n)
  map_add' := map_add _
  left_inv := by
    intro x
    obtain ⟨x,rfl⟩ := emit_onto n x
    rw [AddMonoidHom.comp_apply,descend_emit,choose_proj]
  right_inv := by
    intro x
    rw [AddMonoidHom.comp_apply,descend_emit,proj_choose]

theorem emit_diff (x : Chain (n+1) (Total P)) :
    ((orbitFunctor P).map (diff P n)).hom (emit (n+1) x) = emit n (d n x) := by
  rfl

theorem orbit_diff (x : Orbit P (n+1)) :
    orbitEquiv P n (((orbitFunctor P).map (diff P n)).hom x) =
      d n (orbitEquiv P (n+1) x) := by
  obtain ⟨x,rfl⟩ := emit_onto (n+1) x
  have h (k : ℕ) (z : Chain k (Total P)) : orbitEquiv P k (emit k z) = push k proj z :=
    descend_emit z
  rw [emit_diff,h,h,d_push]

end TwoLink.External.Milnor
