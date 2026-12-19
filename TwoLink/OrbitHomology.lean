module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Homology of permutation modules

For a transitive action with stabilizer S we identify finitely supported
functions with the induction of the trivial S-module. Keeping the action
explicit allows the same construction on cosets and on a quotient group.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Finsupp

namespace TwoLink.Algebra

structure Orbit {G : Type} [Group G] (S : Subgroup G) (X : Type) where
  act : G → X → X
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  base : X
  hit : ∀ x, ∃ g, act g base = x
  stab : ∀ g, act g base = base ↔ g ∈ S

namespace Orbit

variable {G X : Type} [Group G] {S : Subgroup G} (o : Orbit S X)
  (A : Type) [AddCommGroup A]

def translate (g : G) : (X →₀ A) →ₗ[ℤ] (X →₀ A) :=
  lsum ℤ fun x => lsingle (o.act g x)

@[simp] lemma translate_single (g : G) (x : X) (a : A) :
    o.translate A g (single x a) = single (o.act g x) a := by
  simp [translate]

def permutation : Representation ℤ G (X →₀ A) where
  toFun := o.translate A
  map_one' := by
    apply lhom_ext
    intro x a
    rw [translate_single, o.one]
    rfl
  map_mul' g h := by
    apply lhom_ext
    intro x a
    change o.translate A (g * h) _ = o.translate A g (o.translate A h _)
    rw [translate_single, translate_single, translate_single, o.mul]

abbrev moduleRep := Rep.of (o.permutation A)

@[simp] lemma perm_single (g : G) (x : X) (a : A) :
    o.permutation A g (single x a) = single (o.act g x) a :=
  o.translate_single A g x a

def augLin : (X →₀ A) →ₗ[ℤ] A := lsum ℤ fun _ => LinearMap.id

@[simp] lemma aug_single (x : X) (a : A) : augLin A (single x a) = a := by
  simp [augLin]

def aug : o.moduleRep A ⟶ Rep.trivial ℤ G A :=
  Rep.ofHom ⟨augLin A, fun g => by
    apply lhom_ext
    intro x a
    change augLin A (o.permutation A g _) = augLin A _
    rw [perm_single, aug_single, aug_single]⟩

def point : Rep.trivial ℤ S A ⟶ Rep.res S.subtype (o.moduleRep A) :=
  Rep.ofHom ⟨lsingle o.base, fun s => by
    apply LinearMap.ext
    intro a
    change single o.base a = o.permutation A (s : G) (single o.base a)
    rw [perm_single, (o.stab _).mpr s.property]⟩

abbrev induced (S : Subgroup G) (A : Type) [AddCommGroup A] :=
  Rep.ind S.subtype (Rep.trivial ℤ S A)

def decode : induced S A ⟶ o.moduleRep A :=
  (Rep.indResHomEquiv S.subtype _ _).symm (o.point A)

def unitMap (S : Subgroup G) (A : Type) [AddCommGroup A] :
    Rep.trivial ℤ S A ⟶ Rep.res S.subtype (induced S A) :=
  Rep.indResHomEquiv S.subtype _ _ (𝟙 _)

def gen (S : Subgroup G) (A : Type) [AddCommGroup A] (g : G) :
    A →ₗ[ℤ] induced S A :=
  (induced S A).ρ g ∘ₗ (unitMap S A).hom.toLinearMap

lemma decode_unit (a : A) :
    (o.decode A).hom ((unitMap S A).hom a) = single o.base a := by
  have h : Rep.indResHomEquiv S.subtype _ _ (o.decode A) = o.point A :=
    LinearEquiv.apply_symm_apply _ _
  exact congrArg (fun f => f.hom a) h

lemma decode_gen (g : G) (a : A) :
    (o.decode A).hom (gen S A g a) = single (o.act g o.base) a := by
  change (o.decode A).hom ((induced S A).ρ g ((unitMap S A).hom a)) = _
  rw [Rep.hom_comm_apply, decode_unit]
  exact o.perm_single A _ _ _

lemma gen_congr {g h : G} (he : o.act g o.base = o.act h o.base) :
    gen S A g = gen S A h := by
  have hm : g⁻¹ * h ∈ S := by
    rw [← o.stab, o.mul, ← he, ← o.mul, inv_mul_cancel, o.one]
  apply LinearMap.ext
  intro a
  have hs : (unitMap S A).hom a =
      (induced S A).ρ (g⁻¹ * h) ((unitMap S A).hom a) :=
    Rep.hom_comm_apply (unitMap S A) ⟨_,hm⟩ a
  have hh := congrArg ((induced S A).ρ g) hs
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at hh
  exact hh

def encodeLin : (X →₀ A) →ₗ[ℤ] induced S A :=
  lsum ℤ fun x => gen S A (o.hit x).choose

lemma encode_single (g : G) (a : A) :
    o.encodeLin A (single (o.act g o.base) a) = gen S A g a := by
  rw [encodeLin, lsum_single, o.gen_congr A (o.hit (o.act g o.base)).choose_spec]

def encode : o.moduleRep A ⟶ induced S A :=
  Rep.ofHom ⟨o.encodeLin A, fun g => by
    apply lhom_ext
    intro x a
    obtain ⟨h,rfl⟩ := o.hit x
    change o.encodeLin A (o.permutation A g _) = (induced S A).ρ g (o.encodeLin A _)
    rw [perm_single, ← o.mul, encode_single, encode_single]
    unfold gen
    rw [map_mul]
    rfl⟩

def inductionIso : o.moduleRep A ≅ induced S A where
  hom := o.encode A
  inv := o.decode A
  hom_inv_id := by
    ext x a : 4
    obtain ⟨g,rfl⟩ := o.hit x
    change (o.decode A).hom (o.encodeLin A (single _ a)) = single _ a
    rw [encode_single, decode_gen]
  inv_hom_id := by
    apply (Rep.indResHomEquiv S.subtype _ _).injective
    ext a
    change o.encodeLin A ((o.decode A).hom ((unitMap S A).hom a)) = (unitMap S A).hom a
    rw [decode_unit, ← o.one o.base, encode_single]
    unfold gen
    rw [map_one]
    rfl

/-- Shapiro in coordinates, for an arbitrary abelian coefficient group. -/
def homologyIso (n : ℕ) :
    groupHomology (o.moduleRep A) n ≅ groupHomology (Rep.trivial ℤ S A) n :=
  (groupHomology.functor ℤ G n).mapIso (o.inductionIso A) ≪≫
    groupHomology.indIso S (Rep.trivial ℤ S A) n

theorem vanish {n : ℕ} (h : Subsingleton (groupHomology (Rep.trivial ℤ S A) n)) :
    Subsingleton (groupHomology (o.moduleRep A) n) :=
  ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso
    (ModuleCat.isZero_iff_subsingleton.mpr h) (o.homologyIso A n))

end Orbit
end TwoLink.Algebra
