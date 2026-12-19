module

public import TwoLink.PresentationH2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Integral H₂ of cyclic covers with a shift basis

The retained stable letter and upper generators need only detect rational
characters. On the other generators, evaluating rational characters on
the core relators gives a square linear map. It is injective by detection
and hence surjective. Apply the integral presentation criterion.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.ShiftBasis

variable {W C A : Type} [Group W] (D : ShiftBasis W C A)

def Detects (B : Type) [AddCommGroup B] : Prop :=
  ∀ f : W →* Multiplicative B, (∀ a, f (D.survivor a) = 1) → f = 1

variable (A) in
def weigh (v : C → ℚ) : Words C A →* Multiplicative ℚ :=
  FreeGroup.lift (Sum.elim (fun i => Multiplicative.ofAdd (v i)) (fun _ => 1))

lemma weigh_core (v : C → ℚ) (i : C) :
    (weigh A v (FreeGroup.of (.inl i))).toAdd = v i := by
  rw [weigh, FreeGroup.lift_apply_of]
  rfl

lemma weigh_add (v w : C → ℚ) : weigh A (v+w) = weigh A v * weigh A w := by
  apply FreeGroup.ext_hom
  rintro (i | a)
  · simp only [weigh, FreeGroup.lift_apply_of, MonoidHom.mul_apply]
    rfl
  · simp [weigh]

lemma weigh_smul (q : ℚ) (v : C → ℚ) (w : Words C A) :
    (weigh A (q • v) w).toAdd = q • (weigh A v w).toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rcases i with i | a
    · rw [weigh_core, weigh_core, Pi.smul_apply]
    · simp [weigh]
  | inv_of i ih => simp only [map_inv, toAdd_inv, ih, smul_neg]
  | mul x y hx hy => simp only [map_mul, toAdd_mul, hx, hy, smul_add]

def relationMatrix : (C → ℚ) →ₗ[ℚ] (C → ℚ) where
  toFun v i := (weigh A v (D.rel i)).toAdd
  map_add' v w := by
    funext i
    rw [weigh_add, MonoidHom.mul_apply]
    rfl
  map_smul' q v := funext fun _ => weigh_smul q v _

theorem relationMatrix_injective (h : D.Detects ℚ) :
    Function.Injective D.relationMatrix := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he (i : C) : weigh A v (D.rel i) = 1 :=
    Multiplicative.toAdd.injective (congrFun hv i)
  obtain ⟨f,hf⟩ := D.lift _ he
  have h1 : f = 1 := by
    apply h
    intro a
    have hx := DFunLike.congr_fun hf (FreeGroup.of (.inr a))
    rw [MonoidHom.comp_apply, π_of, weigh, FreeGroup.lift_apply_of] at hx
    exact hx
  funext i
  rw [← weigh_core (A := A) v i, ← hf, h1]
  rfl

theorem h₂ [Finite C] (h : D.Detects ℚ) : H2Zero W := by
  apply Bar.h₂_of_independent_relators D.π D.π_surjective D.rel D.presentation
  intro v
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (D.relationMatrix_injective h) v
  exact ⟨weigh A u, fun i => congrFun hu i⟩

end TwoLink.Algebra.ShiftBasis
