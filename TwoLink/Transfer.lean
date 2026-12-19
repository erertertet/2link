module

public import TwoLink.OrbitHomology
public import Mathlib.GroupTheory.Index

/-!
# Descent along two finite covers of coprime degrees

The transfer and augmentation are constructed on the permutation module.
The proof works integrally, including for torsion coefficient groups.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Finsupp

namespace TwoLink.Algebra

variable {G : Type} [Group G]

theorem homology_additive {k : Type} [CommRing k] (n : ℕ) : (groupHomology.functor k G n).Additive where
  map_add {U V} f g := by
    have ha : groupHomology.chainsMap (MonoidHom.id G) (f + g) =
        groupHomology.chainsMap (MonoidHom.id G) f +
          groupHomology.chainsMap (MonoidHom.id G) g := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext (α := Fin i → G) (M := U) (N := (Fin i → G) →₀ V) (R := k) ?_
      intro x a
      change (groupHomology.chainsMap (MonoidHom.id G) (f+g)).f i (single x a) =
        (groupHomology.chainsMap (MonoidHom.id G) f).f i (single x a) +
        (groupHomology.chainsMap (MonoidHom.id G) g).f i (single x a)
      rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
        groupHomology.chainsMap_f_single, ← single_add]
      rfl
    simp only [groupHomology.functor_map, groupHomology.map, ha,
      HomologicalComplex.homologyMap_add]

namespace Orbit

def cosets (S : Subgroup G) : Orbit S (G ⧸ S) where
  act g x := g • x
  one := one_smul G
  mul := mul_smul
  base := ↑(1 : G)
  hit x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g,?_⟩
    change (↑(g * 1) : G ⧸ S) = ↑g
    rw [mul_one]
  stab g := by
    change (↑(g * 1) : G ⧸ S) = ↑(1 : G) ↔ _
    rw [QuotientGroup.eq, mul_one, mul_one, S.inv_mem_iff]

variable {X : Type} {S : Subgroup G} (o : Orbit S X) [Fintype X]
  (A : Type) [AddCommGroup A]

def actEquiv (g : G) : X ≃ X where
  toFun := o.act g
  invFun := o.act g⁻¹
  left_inv x := by rw [← o.mul, inv_mul_cancel, o.one]
  right_inv x := by rw [← o.mul, mul_inv_cancel, o.one]

def normLin : A →ₗ[ℤ] (X →₀ A) := ∑ x : X, lsingle x

lemma normLin_apply (a : A) : normLin A a = ∑ x : X, single x a := by
  simp [normLin, LinearMap.sum_apply]

def norm : Rep.trivial ℤ G A ⟶ o.moduleRep A :=
  Rep.ofHom ⟨normLin A, fun g => by
    apply LinearMap.ext
    intro a
    change normLin A a = o.permutation A g (normLin A a)
    rw [normLin_apply, map_sum]
    simp only [perm_single]
    exact ((o.actEquiv g).sum_comp (fun x => single x a)).symm⟩

lemma norm_aug : o.norm A ≫ o.aug A = Fintype.card X • 𝟙 (Rep.trivial ℤ G A) := by
  ext a
  change augLin A (normLin A a) = Fintype.card X • a
  simp [normLin_apply, map_sum]

end Orbit

theorem transfer_annihilates (S : Subgroup G) [S.FiniteIndex]
    (A : Type) [AddCommGroup A] {n : ℕ}
    (h : Subsingleton (groupHomology (Rep.trivial ℤ S A) n)) :
    S.index • 𝟙 (groupHomology (Rep.trivial ℤ G A) n) = 0 := by
  let := Fintype.ofFinite (G ⧸ S)
  let o := Orbit.cosets S
  let F := groupHomology.functor ℤ G n
  let : F.Additive := homology_additive n
  have hz : IsZero (F.obj (o.moduleRep A)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (o.vanish A h)
  change S.index • 𝟙 (F.obj (Rep.trivial ℤ G A)) = 0
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← F.map_id, ← F.map_nsmul,
    ← o.norm_aug, F.map_comp, hz.eq_of_tgt (F.map (o.norm A)) 0, zero_comp]

lemma coprime_annihilators {B : Type} [AddCommGroup B] {a b : ℕ} (hc : a.Coprime b)
    (x : B) (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have h : (1 : ℤ) = ↑a * a.gcdA b + ↑b * a.gcdB b := by
    simpa only [hc.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab a b
  calc
    x = (1 : ℤ) • x := (one_smul _ _).symm
    _ = 0 := by
      rw [h, add_smul, mul_comm _ (a.gcdA b), mul_comm _ (a.gcdB b),
        mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ha, hb, smul_zero, smul_zero, add_zero]

/-- No normality or finite generation assumption is needed for descent. -/
theorem vanish_of_coprime_covers (S T : Subgroup G) [S.FiniteIndex] [T.FiniteIndex]
    (hc : S.index.Coprime T.index) (A : Type) [AddCommGroup A] {n : ℕ}
    (hS : Subsingleton (groupHomology (Rep.trivial ℤ S A) n))
    (hT : Subsingleton (groupHomology (Rep.trivial ℤ T A) n)) :
    Subsingleton (groupHomology (Rep.trivial ℤ G A) n) := by
  apply ModuleCat.isZero_iff_subsingleton.mp
  rw [IsZero.iff_id_eq_zero]
  exact coprime_annihilators hc _ (transfer_annihilates S A hS) (transfer_annihilates T A hT)

end TwoLink.Algebra
