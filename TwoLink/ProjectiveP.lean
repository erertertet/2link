module

public import TwoLink.PComparison
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Data.ZMod.Basic

/-!
# Finite p-group lifting and cyclic shifts

We use the projectivity of the free group only for finite p-groups. A
wreath-product lift of a character and a quotient records both the
character (by augmentation) and the quotient (by projection).
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

variable {W F : Type} [Group W] [Group F] {p : ℕ}

/-- Lifting property against epimorphisms of finite p-groups. -/
def ProjectiveP (p : ℕ) (W : Type) [Group W] : Prop :=
  ∀ (M L : Type) [Group M] [Group L] [Finite M] [Finite L],
    IsPGroup p M → IsPGroup p L → ∀ (q : M →* L), Function.Surjective q →
    ∀ f : W →* L, ∃ g : W →* M, q.comp g = f

theorem PComparison.projective [IsFreeGroup F] {j : F →* W}
    (h : PComparison p j) : ProjectiveP p W := by
  intro M L _ _ _ _ hm hl q hq f
  choose s hs using hq
  let a := IsFreeGroup.lift (G := F) (fun i => s (f (j (IsFreeGroup.of i))))
  obtain ⟨g,hg⟩ := (h M hm).2 a
  refine ⟨g,(h L hl).1 ?_⟩
  change (q.comp g).comp j = f.comp j
  rw [MonoidHom.comp_assoc, show g.comp j = a from hg]
  apply IsFreeGroup.ext_hom
  intro i
  simp only [a, MonoidHom.comp_apply, IsFreeGroup.lift_of, hs]

abbrev ModChar (n : ℕ) := Multiplicative (ZMod n)

lemma card_modChar (n : ℕ) : Nat.card (ModChar n) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

theorem pgroup_modChar (p : ℕ) : IsPGroup p (ModChar p) :=
  IsPGroup.of_card (n := 1) (by rw [card_modChar, pow_one])

namespace Wreath

variable {K Q : Type} [CommGroup K] [Group Q] [Fintype Q]

def augment : K ≀ᵣ Q →* K :=
  MonoidHom.mk' (fun w => ∏ x, w.left x) (by
    intro u v
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, Finset.prod_mul_distrib]
    rw [show (∏ x, v.left (u.right⁻¹ * x)) = ∏ x, v.left x from
      Equiv.prod_comp (Equiv.mulLeft u.right⁻¹) v.left])

theorem augment_surj : Function.Surjective
    ((augment (K := K) (Q := Q)).prod RegularWreathProduct.rightHom) := by
  classical
  rintro ⟨a,x⟩
  refine ⟨⟨fun y => if (1 : Q) = y then a else 1, x⟩, Prod.ext ?_ rfl⟩
  exact Fintype.prod_ite_eq (1 : Q) (fun _ => a)

variable [Fact p.Prime]

theorem lift (h : ProjectiveP p W) (hq : IsPGroup p Q)
    (a : W →* ModChar p) (q : W →* Q) :
    ∃ m : W →* ModChar p ≀ᵣ Q,
      (∀ x, (m x).right = q x) ∧ (∀ x, (∏ y, (m x).left y) = a x) := by
  obtain ⟨m,hm⟩ := h _ _ (pgroup_wreath (pgroup_modChar p) hq)
    (pgroup_prod (pgroup_modChar p) hq) _ augment_surj (a.prod q)
  exact ⟨m,fun x => congrArg Prod.snd (DFunLike.congr_fun hm x),
    fun x => congrArg Prod.fst (DFunLike.congr_fun hm x)⟩

omit [Fintype Q] in
lemma conj_left (v c : K ≀ᵣ Q) (hc : c.right = 1) (x : Q) :
    (v*c*v⁻¹).left x = c.left (v.right⁻¹ * x) := by
  simp only [RegularWreathProduct.mul_left, RegularWreathProduct.mul_right,
    RegularWreathProduct.inv_left, Pi.mul_apply, Pi.inv_apply, hc, mul_one, mul_inv_cancel_left]
  rw [mul_comm (v.left x), mul_inv_cancel_right]

end Wreath

section Shift

variable {Q : Type} [CommGroup Q] [Fintype Q] [Fact p.Prime]

/-- If a function is invariant under a nonidentity translation of a
finite abelian p-group, its mod-p augmentation vanishes. -/
lemma product_of_shift (hq : IsPGroup p Q) (f : Q → ModChar p) {v : Q}
    (hv : v ≠ 1) (hf : ∀ x, f (v*x) = f x) : ∏ x, f x = 1 := by
  classical
  let H := Subgroup.zpowers v
  have hs (u : H) (x : Q) : f (x*u) = f x := by
    rw [mul_comm]
    have hu : (u : Q) ∈ Subgroup.closure {v} :=
      (Subgroup.zpowers_eq_closure v) ▸ u.property
    generalize (u : Q) = y at hu ⊢
    induction hu using Subgroup.closure_induction generalizing x with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha, hf]
    | one => rw [one_mul]
    | mul a b _ _ ha hb => rw [mul_assoc, ha, hb]
    | inv a _ ha => simpa only [mul_inv_cancel_left] using (ha (a⁻¹*x)).symm
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (Q ⧸ H)
  let q := QuotientGroup.mk' H
  obtain ⟨s,hr,_⟩ := section_one q (QuotientGroup.mk'_surjective H)
  let t (x : Q) : H := ⟨(s (q x))⁻¹ * x, (QuotientGroup.eq_one_iff _).mp (by
    change q _ = 1
    rw [map_mul, map_inv, hr, inv_mul_cancel])⟩
  let e : Q ≃ (Q ⧸ H) × H := {
    toFun := fun x => (q x, t x)
    invFun := fun b => s b.1 * b.2
    left_inv := fun x => mul_inv_cancel_left _ _
    right_inv := by
      rintro ⟨x,u⟩
      have hh : q (s x * u) = x := by
        rw [map_mul, hr, show q u = 1 from (QuotientGroup.eq_one_iff _).mpr u.property, mul_one]
      refine Prod.ext hh (Subtype.ext ?_)
      change (s (q (s x * u)))⁻¹ * (s x * u) = (u : Q)
      rw [hh, inv_mul_cancel_left]
  }
  rw [← e.symm.prod_comp f, Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  change (∏ u : H, f (s x * (u : Q))) = 1
  simp only [hs, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [show Nat.card H = orderOf v from Nat.card_zpowers _]
  exact (orderOf_dvd_natCard _).trans (by rw [card_modChar]; exact hq.dvd_orderOf hv)

end Shift
end TwoLink.Algebra
