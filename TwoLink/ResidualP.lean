module

public import TwoLink.Normalizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Detection in a normal p-cover and the full normalizer obstruction

For any nontrivial image in a residually p group, choose a smallest
finite p-group in which that image is nontrivial. Modulo a central group
of order p the image is trivial. Pulling this central group back gives
the finite stage needed for the normalizer test.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {W C F Q : Type} [Group W] [Group C] [Group F] [Group Q] {p : ℕ}

def ResiduallyP (p : ℕ) (W : Type) [Group W] : Prop :=
  ∀ x : W, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
    IsPGroup p Q ∧ ∃ f : W →* Q, f x ≠ 1

theorem ResiduallyP.subgroup (h : ResiduallyP p W) (S : Subgroup W) : ResiduallyP p S := by
  intro x hx
  obtain ⟨Q,_,_,hQ,f,hf⟩ := h x (fun he => hx (Subtype.ext he))
  exact ⟨Q, inferInstance, inferInstance, hQ, f.comp S.subtype, hf⟩

variable [Fact p.Prime]

theorem central_order_p [Finite Q] [Nontrivial Q] (hQ : IsPGroup p Q) :
    ∃ Z : Subgroup Q, Z ≤ Subgroup.center Q ∧ Nat.card Z = p := by
  have hZ := hQ.to_subgroup (Subgroup.center Q)
  obtain ⟨n,hn,he⟩ := hZ.nontrivial_iff_card.mp hQ.center_nontrivial
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) p
    (by rw [he]; exact dvd_pow_self _ hn.ne')
  refine ⟨Subgroup.zpowers (z : Q),
    (Subgroup.zpowers_le.mpr z.property), ?_⟩
  rw [Nat.card_zpowers]
  exact (orderOf_injective (Subgroup.center Q).subtype Subtype.val_injective z).trans hz

theorem ResiduallyP.detect_image (h : ResiduallyP p W) (i : C →* W) (hi : ∃ x, i x ≠ 1) :
    ∃ (T : Subgroup W) (_ : T.Normal) (_ : T.FiniteIndex), IsPGroup p (W ⧸ T) ∧
      ∃ (l : C →* T) (a : T →* ModChar p), T.subtype.comp l = i ∧ ∃ x, a (l x) ≠ 1 := by
  classical
  let D (n : ℕ) := ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
    IsPGroup p Q ∧ Nat.card Q = n ∧ ∃ (f : W →* Q) (x : C), f (i x) ≠ 1
  have hex : ∃ n, D n := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨Q,_,_,hQ,f,hf⟩ := h _ hx
    exact ⟨_, Q, inferInstance, inferInstance, hQ, rfl, f, x, hf⟩
  obtain ⟨Q,_,_,hQ,hmin,f,x,hx⟩ := Nat.find_spec hex
  have : Nontrivial Q := ⟨_,_,hx⟩
  obtain ⟨Z,hZ,hcard⟩ := central_order_p hQ
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  let q := QuotientGroup.mk' Z
  have lt : Nat.card (Q ⧸ Z) < Nat.find hex := by
    rw [← hmin, ← Z.index_mul_card, hcard, ← Subgroup.index_eq_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Z.index_ne_zero) (Fact.out : p.Prime).one_lt
  have hz (c : C) : f (i c) ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra he
    exact Nat.find_min hex lt ⟨Q ⧸ Z, inferInstance, inferInstance, hQ.to_quotient Z, rfl,
      q.comp f, c, he⟩
  let T := (q.comp f).ker
  have hd : IsPGroup p (W ⧸ T) :=
    ((hQ.to_quotient Z).to_subgroup (q.comp f).range).of_equiv
      (QuotientGroup.quotientKerEquivRange (q.comp f)).symm
  have hT : T.FiniteIndex := ⟨by
    rw [show T = (q.comp f).ker from rfl, Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  let l := i.codRestrict T (fun c => (QuotientGroup.eq_one_iff _).mpr (hz c))
  let b : T →* Z := (f.comp T.subtype).codRestrict Z
    (fun w => (QuotientGroup.eq_one_iff _).mp w.property)
  let e := mulEquivOfPrimeCardEq hcard (card_modChar p)
  refine ⟨T, inferInstance, hT, hd, l, e.toMonoidHom.comp b, rfl, x, ?_⟩
  intro he
  apply hx
  have hz' : b (l x) = 1 := e.injective (he.trans (map_one e).symm)
  exact congrArg Z.subtype hz'

/-- No nontrivial finitely generated subgroup in a character kernel can
be normalized by a nonzero-height element. The normalizing automorphism
is allowed to be specified on an abstract source C. -/
theorem no_normalized_image [Group.FG C] [IsFreeGroup F] {j : F →* W}
    (cmp : PComparison p j) (sep : ResiduallyP p W)
    (i : C →* W) (α : MulAut C) (v : W) (ha : ∀ x, i (α x) = v * i x * v⁻¹)
    (χ : W →* Multiplicative ℤ) (hv : χ v ≠ 1) (hi : ∀ x, χ (i x) = 1) :
    ∀ c, i c = 1 := by
  intro c
  by_contra hc
  obtain ⟨T,_,_,ht,l,a,hl,x,hx⟩ := sep.detect_image i ⟨c,hc⟩
  let u : T := ⟨v^T.index,T.pow_index_mem v⟩
  have hu : (χ.comp T.subtype) u ≠ 1 := height_pow_ne hv (Nat.pos_of_ne_zero T.index_ne_zero)
  have hconj (y : C) : l ((α ^ T.index) y) = u * l y * u⁻¹ := by
    apply Subtype.ext
    have he (z : C) : (l z : W) = i z := DFunLike.congr_fun hl z
    rw [he, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, he]
    exact conj_powers i α v ha _ y
  apply hx
  exact character_vanish_of_normalized (cmp.cover T ht).projective l _ u hconj _ hu
    (fun z => (congrArg χ (DFunLike.congr_fun hl z)).trans (hi z)) a x

theorem normalizer_le_kernel [IsFreeGroup F] {j : F →* W}
    (cmp : PComparison p j) (sep : ResiduallyP p W)
    (χ : W →* Multiplicative ℤ) (S : Subgroup W) [Group.FG S]
    (hs : S ≤ χ.ker) (hne : S ≠ ⊥) : Subgroup.normalizer (S : Set W) ≤ χ.ker := by
  intro v hv
  by_contra hχ
  have h := no_normalized_image cmp sep S.subtype (S.normalizerMonoidHom ⟨v,hv⟩)
    v (fun _ => rfl) χ hχ (fun x => hs x.property)
  exact hne (eq_bot_iff.mpr (fun x hx => h ⟨x,hx⟩))

end TwoLink.Algebra
