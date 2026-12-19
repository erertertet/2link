module

public import TwoLink.ResidualP
public import TwoLink.Intersection

/-!
# Counting characters on retracts

In a residually p group, a subgroup detecting mod-p characters determines
all homomorphisms to finite p-groups. Thus any proper retract of a finitely
generated residually p group has strictly fewer mod-p characters.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {C D Q : Type} [Group C] [Group D] [Group Q] {p : ℕ}

def charCount (p : ℕ) (C : Type) [Group C] := Nat.card (C →* ModChar p)

theorem charCount_congr (p : ℕ) (e : C ≃* D) : charCount p C = charCount p D := by
  apply Nat.card_congr
  exact {
    toFun := fun f => f.comp e.symm.toMonoidHom
    invFun := fun g => g.comp e.toMonoidHom
    left_inv := fun f => MonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)
    right_inv := fun g => MonoidHom.ext fun x => congrArg g (e.apply_symm_apply x)
  }

variable [Fact p.Prime]

theorem agree_on_characters (i : D →* C)
    (hd : ∀ f : C →* ModChar p, f.comp i = 1 → f = 1)
    [Finite Q] (hQ : IsPGroup p Q) (f g : C →* Q) (he : f.comp i = g.comp i) : f = g := by
  classical
  by_contra ne
  let Bad (n : ℕ) := ∃ (T : Type) (_ : Group T) (_ : Finite T), IsPGroup p T ∧ Nat.card T = n ∧
    ∃ a b : C →* T, a.comp i = b.comp i ∧ a ≠ b
  have hbad : ∃ n, Bad n := ⟨_,Q,inferInstance,inferInstance,hQ,rfl,f,g,he,ne⟩
  obtain ⟨T,_,_,ht,hmin,a,b,hab,hn⟩ := Nat.find_spec hbad
  have : Nontrivial T := by
    by_contra! h
    exact hn (MonoidHom.ext fun x => Subsingleton.elim _ _)
  obtain ⟨Z,hZ,hz⟩ := central_order_p ht
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  let q := QuotientGroup.mk' Z
  have lt : Nat.card (T ⧸ Z) < Nat.find hbad := by
    rw [← hmin, ← Z.index_mul_card, hz, ← Subgroup.index_eq_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Z.index_ne_zero) (Fact.out : p.Prime).one_lt
  have eq : q.comp a = q.comp b := by
    by_contra he'
    apply Nat.find_min hbad lt
    exact ⟨T ⧸ Z,inferInstance,inferInstance,ht.to_quotient Z,rfl,q.comp a,q.comp b,
      by rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hab], he'⟩
  let δ (x : C) : Z := ⟨a x / b x, QuotientGroup.eq_iff_div_mem.mp (DFunLike.congr_fun eq x)⟩
  have fac (x : C) : (δ x : T) * b x = a x := div_mul_cancel _ _
  have mul (x y : C) : δ (x*y) = δ x * δ y := by
    apply Subtype.ext
    apply mul_right_cancel (b := b (x*y))
    rw [fac, Subgroup.coe_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (δ y : T),
      ← (Subgroup.mem_center_iff.mp (hZ (δ y).property) (b x)), mul_assoc (b x),
      fac, ← mul_assoc, fac]
  let e := mulEquivOfPrimeCardEq hz (card_modChar p)
  let u := e.toMonoidHom.comp (MonoidHom.mk' δ mul)
  have hu : u.comp i = 1 := by
    apply MonoidHom.ext
    intro x
    have hx : δ (i x) = 1 := Subtype.ext (div_eq_one.mpr (DFunLike.congr_fun hab x))
    change e (δ (i x)) = 1
    rw [hx, map_one]
  have h := hd u hu
  apply hn
  apply MonoidHom.ext
  intro x
  have hx : e (δ x) = 1 := DFunLike.congr_fun h x
  have hx' : δ x = 1 := e.injective (hx.trans (map_one e).symm)
  exact div_eq_one.mp (congrArg Z.subtype hx')

theorem ResiduallyP.rigid (h : ResiduallyP p C) (i : D →* C)
    (hd : ∀ f : C →* ModChar p, f.comp i = 1 → f = 1)
    (u : C →* C) (hu : u.comp i = i) : u = MonoidHom.id C := by
  apply MonoidHom.ext
  intro x
  by_contra hn
  obtain ⟨T,_,_,ht,a,ha⟩ := h (u x / x) (mt div_eq_one.mp hn)
  have he := agree_on_characters i hd ht (a.comp u) a (by rw [MonoidHom.comp_assoc, hu])
  exact ha ((map_div a _ _).trans (div_eq_one.mpr (DFunLike.congr_fun he x)))

theorem ResiduallyP.nonzero_char (h : ResiduallyP p C) (hne : ¬IsFreeGroup C) :
    ∃ f : C →* ModChar p, f ≠ 1 := by
  by_contra! ht
  have he := h.rigid (1 : C →* C) (fun f _ => ht f) 1 rfl
  apply hne
  refine free_of_injection (1 : C →* FreeGroup Unit) (fun x y _ => ?_)
  exact (DFunLike.congr_fun he x).symm.trans (DFunLike.congr_fun he y)

theorem ResiduallyP.retract_onto [Group.FG C] (h : ResiduallyP p C)
    (i : D →* C) (r : C →* D) (hr : ∀ x, r (i x) = x) (hc : charCount p C ≤ charCount p D) :
    Function.Surjective i := by
  have : Finite (C →* ModChar p) := finite_hom_of_fg
  let t (f : C →* ModChar p) := f.comp i
  have ht : Function.Surjective t := fun g => ⟨g.comp r, MonoidHom.ext fun x => congrArg g (hr x)⟩
  have hd : ∀ f : C →* ModChar p, f.comp i = 1 → f = 1 :=
    fun f hf => (ht.bijective_of_nat_card_le hc).injective (show t f = t 1 from hf)
  have he := h.rigid i hd (i.comp r) (MonoidHom.ext fun x => congrArg i (hr x))
  exact fun x => ⟨r x, DFunLike.congr_fun he x⟩

end TwoLink.Algebra
