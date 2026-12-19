module

public import TwoLink.ProjectiveP

/-!
# The normalizer test via periodic characters

A normalizing element acts periodically on all mod-p characters of a
finitely generated subgroup. A single high cyclic cover then suffices:
if the character comes from the ambient group, the lift to the regular
wreath product makes it the augmentation of a periodic function. Thus it
vanishes. No dimension estimates for covering graphs are needed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {C K W : Type} [Group C] [Group K] [Group W] {p : ℕ}

theorem finite_hom_of_fg [Group.FG C] [Finite K] : Finite (C →* K) := by
  obtain ⟨S,hg,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG C)
  have : Finite S := hs
  exact Finite.of_injective (fun f : C →* K => fun x : S => f x)
    (fun _ _ h => MonoidHom.eq_of_eqOn_dense hg (fun x hx => congrFun h ⟨x,hx⟩))

theorem uniform_period (K : Type) [Group K] [Finite K] [Group.FG C] (α : MulAut C) :
    ∃ n : ℕ, 0 < n ∧ ∀ (f : C →* K) x, f ((α ^ n) x) = f x := by
  let σ : Equiv.Perm (C →* K) := {
    toFun f := f.comp α.toMonoidHom
    invFun f := f.comp α.symm.toMonoidHom
    left_inv f := MonoidHom.ext fun x => congrArg f (α.apply_symm_apply x)
    right_inv f := MonoidHom.ext fun x => congrArg f (α.symm_apply_apply x)
  }
  have hp (n : ℕ) (f : C →* K) (x : C) : (σ^n) f x = f ((α^n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' σ, pow_succ α, Equiv.Perm.mul_apply, MulAut.mul_apply]
      exact ih (α x)
  have : Finite (C →* K) := finite_hom_of_fg
  refine ⟨orderOf σ,orderOf_pos _,fun f x => ?_⟩
  rw [← hp, pow_orderOf_eq_one]
  rfl

theorem conj_powers (i : C →* W) (α : MulAut C) (v : W)
    (ha : ∀ x, i (α x) = v * i x * v⁻¹) (n : ℕ) (x : C) :
    i ((α^n) x) = v^n * i x * (v^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' α, MulAut.mul_apply, ha, ih, pow_succ' v, mul_inv_rev]
    simp only [mul_assoc]

theorem height_pow_ne {χ : W →* Multiplicative ℤ} {v : W}
    (hv : χ v ≠ 1) {n : ℕ} (hn : 0 < n) : χ (v^n) ≠ 1 := by
  have hh : (χ v).toAdd ≠ 0 := fun h => hv (Multiplicative.toAdd.injective h)
  intro he
  have h := congrArg Multiplicative.toAdd he
  rw [map_pow, toAdd_pow, nsmul_eq_mul, toAdd_one] at h
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr hn.ne') hh) h

variable [Fact p.Prime]

theorem reduce_height {χ : W →* Multiplicative ℤ} {v : W}
    (p : ℕ) [Fact p.Prime] (hv : χ v ≠ 1) :
    ∃ (e : ℕ) (q : W →* ModChar (p^e)), q v ≠ 1 ∧ χ.ker ≤ q.ker := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (χ v).toAdd.natAbs
    (Fact.out : p.Prime).one_lt
  let q := (Int.castAddHom (ZMod (p^e))).toMultiplicative.comp χ
  refine ⟨e,q,?_,fun x hx => ?_⟩
  · intro h
    have hd : ((p^e : ℕ) : ℤ) ∣ (χ v).toAdd :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Multiplicative.toAdd h)
    have hn : (χ v).toAdd ≠ 0 := fun h => hv (Multiplicative.toAdd.injective h)
    have ht := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at ht
    exact (not_le.mpr he) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ht)
  · simp only [MonoidHom.mem_ker, q, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

/-- The normalizer test at one finite stage of the tower. -/
theorem character_vanish_of_normalized [Group.FG C] (proj : ProjectiveP p W)
    (i : C →* W) (α : MulAut C) (v : W) (ha : ∀ x, i (α x) = v * i x * v⁻¹)
    (χ : W →* Multiplicative ℤ) (hv : χ v ≠ 1) (hi : ∀ x, χ (i x) = 1)
    (a : W →* ModChar p) (c : C) : a (i c) = 1 := by
  obtain ⟨n,hn,hper⟩ := uniform_period (ModChar p) α
  obtain ⟨e,q,hq,hker⟩ := reduce_height p (height_pow_ne hv hn)
  have hQ : IsPGroup p (ModChar (p^e)) := IsPGroup.of_card (card_modChar _)
  obtain ⟨m,hm,he⟩ := Wreath.lift proj hQ a q
  have hid (x : C) : (m (i x)).right = 1 := (hm _).trans (hker (hi x))
  let f (y : ModChar (p^e)) : C →* ModChar p :=
    MonoidHom.mk' (fun x => (m (i x)).left y) (by
      intro x z
      rw [map_mul, map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, hid,
        inv_one, one_mul])
  rw [← he]
  apply product_of_shift hQ _ (v := (m (v^n)).right⁻¹)
  · rw [hm]
    exact inv_ne_one.mpr hq
  · intro y
    have ht := hper (f y) c
    change (m (i ((α^n) c))).left y = _ at ht
    rw [conj_powers i α v ha, map_mul, map_mul, map_inv, Wreath.conj_left _ _ (hid c)] at ht
    exact ht

end TwoLink.Algebra
