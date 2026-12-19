module

public import TwoLink.ShiftHomology
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Mod-p detection of rational characters

For a finitely generated group, a nonzero rational character can be
rescaled to have integral values. Divide by p as long as the reduction
is zero. This gives a finite test for each homology calculation.
-/

@[expose] public section
noncomputable section

open scoped nonZeroDivisors
namespace TwoLink.Algebra

variable {W X : Type} [Group W] {s : X → W} {p : ℕ}

/-- The elements s detect maps to the additive group B. -/
def DetectsCharacters (s : X → W) (B : Type) [AddCommGroup B] : Prop :=
  ∀ f : W →* Multiplicative B, (∀ a, f (s a) = 1) → f = 1

theorem clear_character [Group.FG W] (f : W →* Multiplicative ℚ) :
    ∃ g : W →* Multiplicative ℤ, ∀ x, g x = 1 ↔ f x = 1 := by
  obtain ⟨_,S,_,hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG W)
  obtain ⟨k,hk⟩ := IsLocalization.exist_integer_multiples ℤ⁰ S (fun x => (f x).toAdd)
  have all (x : W) : IsLocalization.IsInteger ℤ ((k : ℤ) • (f x).toAdd) := by
    have hx : x ∈ Subgroup.closure (S : Set W) := hS ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hk x hx
    | one => rw [map_one, toAdd_one, smul_zero]; exact IsLocalization.isInteger_zero
    | mul x y _ _ h h' =>
      rw [map_mul, toAdd_mul, smul_add]
      exact IsLocalization.isInteger_add h h'
    | inv x _ h =>
      rw [map_inv, toAdd_inv, smul_neg]
      simpa only [neg_one_smul] using IsLocalization.isInteger_smul (a := (-1 : ℤ)) h
  have hnum (x : W) : ∃ n : ℤ, (n : ℚ) = (k : ℤ) • (f x).toAdd := all x
  choose v hv using hnum
  have add (x y : W) : v (x*y) = v x + v y := by
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_add, hv, hv, hv, map_mul, toAdd_mul, smul_add]
  let g := MonoidHom.mk' (fun x => Multiplicative.ofAdd (v x))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  refine ⟨g,fun x => ?_⟩
  have hn : ((k : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero k.property)
  change Multiplicative.ofAdd (v x) = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff
    (a := f x)]
  change v x = 0 ↔ (f x).toAdd = 0
  rw [← (Int.cast_injective (α := ℚ)).eq_iff, hv, Int.cast_zero, zsmul_eq_mul,
    mul_eq_zero, or_iff_right hn]

theorem DetectsCharacters.integral (hp : 1 < p) (h : DetectsCharacters s (ZMod p)) :
    DetectsCharacters s ℤ := by
  intro f hf
  apply MonoidHom.ext
  intro x
  change f x = 1
  have vanish (n : ℕ) : ∀ g : W →* Multiplicative ℤ, (∀ a, g (s a) = 1) →
      (g x).toAdd.natAbs = n → g x = 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg hn
      by_cases hz : g x = 1
      · exact hz
      have hm := h ((Int.castAddHom (ZMod p)).toMultiplicative.comp g)
        (fun a => by rw [MonoidHom.comp_apply, hg, map_one])
      have hd (y : W) : (p : ℤ) ∣ (g y).toAdd := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hm y)
      choose d hd' using hd
      have hp' : (p : ℤ) ≠ 0 := by omega
      have add (y z : W) : d (y*z) = d y + d z := by
        apply mul_left_cancel₀ hp'
        rw [mul_add, ← hd', ← hd', ← hd', map_mul, toAdd_mul]
      let u := MonoidHom.mk' (fun y => Multiplicative.ofAdd (d y))
        (fun y z => congrArg Multiplicative.ofAdd (add y z))
      have hu (a : X) : u (s a) = 1 := by
        apply Multiplicative.toAdd.injective
        change d (s a) = 0
        apply mul_left_cancel₀ hp'
        rw [← hd', hg, toAdd_one, mul_zero]
      have nz : d x ≠ 0 := by
        intro hdx
        apply hz
        apply Multiplicative.toAdd.injective
        rw [hd', hdx, mul_zero, toAdd_one]
      have lt : (d x).natAbs < n := by
        rw [← hn, hd', Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr nz) hp
      exact (nz (congrArg Multiplicative.toAdd (ih _ lt u hu rfl))).elim
  exact vanish _ f hf rfl

theorem DetectsCharacters.rational [Group.FG W] (hp : 1 < p)
    (h : DetectsCharacters s (ZMod p)) : DetectsCharacters s ℚ := by
  intro f hf
  obtain ⟨g,hg⟩ := clear_character f
  have hz := h.integral hp g (fun a => (hg _).mpr (hf a))
  exact MonoidHom.ext fun x => (hg _).mp (DFunLike.congr_fun hz x)

theorem ShiftBasis.h₂_of_mod {C A : Type} [Finite C] [Finite A] (D : ShiftBasis W C A)
    (hp : 1 < p) (h : D.Detects (ZMod p)) : H2Zero W := by
  have : Group.FG W := Group.fg_of_surjective (f := D.π) D.π_surjective
  exact D.h₂ (DetectsCharacters.rational (s := D.survivor) hp h)

end TwoLink.Algebra
