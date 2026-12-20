module

public import TwoLink.External.MilnorSimplex
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Projectivity of the singular chains of the free space

Choose a single lift of each simplex of the orbit space. Specifying the
value of an equivariant homomorphism on those lifts suffices to define
it on all chains. This gives projectivity by lifting generators.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Singular CategoryTheory

variable {P : Type} [Group P] {n : ℕ}

def linear {A B : Type} [AddCommGroup A] [AddCommGroup B] [a : Module ℤ A] [b : Module ℤ B]
    (u : A →+ B) : A →ₗ[ℤ] B where
  toFun := u
  map_add' := map_add u
  map_smul' := fun z x => by
    obtain rfl : AddCommGroup.toIntModule A = a := Subsingleton.elim _ _
    obtain rfl : AddCommGroup.toIntModule B = b := Subsingleton.elim _ _
    exact map_zsmul u z x

def actionChain (P : Type) [Group P] (n : ℕ) : Representation ℤ P (Chain n (Total P)) where
  toFun g := linear (push n (act g))
  map_one' := by
    apply LinearMap.ext
    intro x
    change push n (act (1 : P)) x = x
    rw [act_one,push_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change push n (act (g*h)) x = push n (act g) (push n (act h) x)
    rw [act_mul,push_comp]

abbrev chains (P : Type) [Group P] (n : ℕ) := Rep.of (actionChain P n)

theorem action_single (g : P) (σ : Simplex n (Total P)) :
    (chains P n).ρ g (single σ) = single ((act g).comp σ) := push_single _ _

theorem hom_ext {R : Rep ℤ P} {f g : chains P n ⟶ R}
    (h : ∀ σ, f.hom (single σ) = g.hom (single σ)) : f = g := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  exact fun x => DFunLike.congr_fun (chain_ext (f := f.hom.toLinearMap.toAddMonoidHom)
    (g := g.hom.toLinearMap.toAddMonoidHom) h) x

def extend {R : Rep ℤ P} (f : Simplex n (Base P) → R) : chains P n ⟶ R :=
  let v := fun σ : Simplex n (Total P) => R.ρ (translate σ) (f (proj.comp σ))
  Rep.ofHom ⟨linear (lift v),by
    intro g
    have h : (lift v).comp (push n (act g)) = (R.ρ g).toAddMonoidHom.comp (lift v) := by
      apply chain_ext
      intro σ
      simp only [AddMonoidHom.comp_apply,push_single,lift_single,v,translate_act,
        ← ContinuousMap.comp_assoc,proj_act,map_mul,mul_apply_eq_comp,LinearMap.toAddMonoidHom_coe]
    exact LinearMap.ext fun x => DFunLike.congr_fun h x⟩

theorem extend_single {R : Rep ℤ P} (f : Simplex n (Base P) → R) (σ : Simplex n (Total P)) :
    (extend f).hom (single σ) = R.ρ (translate σ) (f (proj.comp σ)) :=
  lift_single (fun τ : Simplex n (Total P) => R.ρ (translate τ) (f (proj.comp τ))) σ

theorem projective (P : Type) [Group P] (n : ℕ) : Projective (chains P n) := by
  constructor
  intro A B f e he
  choose v hv using fun σ : Simplex n (Base P) =>
    (Rep.epi_iff_surjective e).mp he (f.hom (single (up σ)))
  refine ⟨extend v,hom_ext fun σ => ?_⟩
  change e.hom ((extend v).hom (single σ)) = _
  rw [extend_single,Representation.IntertwiningMap.isIntertwining,hv,
    ← Representation.IntertwiningMap.isIntertwining,action_single,translate_spec]

end TwoLink.External.Milnor
