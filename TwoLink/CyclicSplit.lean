module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Tactic.Group

/-!
# Extending maps over a split cyclic quotient

A character χ and a choice t of height one put a group into the normal
form n t^k. We prove the universal property directly in the original group.
-/

@[expose] public section

namespace TwoLink.Algebra.Cyclic

variable {W H : Type} [Group W] [Group H] {χ : W →* Multiplicative ℤ} {t : W}

theorem height_pow (ht : χ t = Multiplicative.ofAdd 1) (k : ℤ) :
    χ (t ^ k) = Multiplicative.ofAdd k := by
  rw [map_zpow, ht, ← ofAdd_zsmul]
  simp

theorem height_normal (ht : χ t = Multiplicative.ofAdd 1) (n : χ.ker) (k : ℤ) :
    χ ((n : W) * t ^ k) = Multiplicative.ofAdd k := by
  rw [map_mul, MonoidHom.mem_ker.mp n.property, one_mul, height_pow ht]

theorem normalForm (ht : χ t = Multiplicative.ofAdd 1) (w : W) :
    ∃ (n : χ.ker) (k : ℤ), (n : W) * t ^ k = w := by
  let k := (χ w).toAdd
  have h : w / t ^ k ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_div, height_pow ht]
    exact div_eq_one.mpr rfl
  exact ⟨⟨_,h⟩, k, div_mul_cancel _ _⟩

theorem normalForm_unique (ht : χ t = Multiplicative.ofAdd 1) {a b : χ.ker} {i j : ℤ}
    (e : (a : W) * t ^ i = (b : W) * t ^ j) : a = b ∧ i = j := by
  have h := congrArg χ e
  rw [height_normal ht, height_normal ht] at h
  obtain rfl := Multiplicative.ofAdd.injective h
  exact ⟨Subtype.ext (mul_right_cancel e), rfl⟩

theorem conj_zpow (v : χ.ker →* H) (s : H)
    (hv : ∀ n, v (MulAut.conjNormal t n) = s * v n * s⁻¹) (k : ℤ) (n : χ.ker) :
    v (MulAut.conjNormal (t ^ k) n) = s ^ k * v n * (s ^ k)⁻¹ := by
  have hi (a : χ.ker) : v (MulAut.conjNormal t⁻¹ a) = s⁻¹ * v a * s := by
    have e := hv (MulAut.conjNormal t⁻¹ a)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at e
    rw [e]
    group
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_one_add, zpow_one_add, map_mul, MulAut.mul_apply, hv, ih]
    group
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      map_mul, MulAut.mul_apply, hi, ih]
    group

/-- Compatibility with just the generator of the cyclic quotient suffices. -/
theorem lift (ht : χ t = Multiplicative.ofAdd 1) (v : χ.ker →* H) (s : H)
    (hv : ∀ n, v (MulAut.conjNormal t n) = s * v n * s⁻¹) :
    ∃ f : W →* H, f t = s ∧ ∀ n : χ.ker, f n = v n := by
  choose a k ha using normalForm ht
  let f (w : W) := v (a w) * s ^ k w
  have ev (n : χ.ker) (i : ℤ) : f ((n : W) * t ^ i) = v n * s ^ i := by
    obtain ⟨hn, hi⟩ := normalForm_unique ht (ha ((n : W) * t ^ i))
    unfold f
    rw [hn, hi]
  have hm (w w' : W) : f (w * w') = f w * f w' := by
    obtain ⟨n,i,rfl⟩ := normalForm ht w
    obtain ⟨u,j,rfl⟩ := normalForm ht w'
    have eq : ((n : W) * t ^ i) * ((u : W) * t ^ j) =
        ((n * MulAut.conjNormal (t ^ i) u : χ.ker) : W) * t ^ (i + j) := by
      rw [Subgroup.coe_mul, MulAut.conjNormal_apply, zpow_add]
      group
    rw [ev n, ev u, eq, ev, map_mul, conj_zpow v s hv, zpow_add]
    group
  refine ⟨MonoidHom.mk' f hm, ?_, ?_⟩
  · simpa using ev 1 1
  · intro n
    simpa using ev n 0

end TwoLink.Algebra.Cyclic
