module

public import TwoLink.CentralLift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Detecting integral H₂ using injective coefficients

Embed the quotient of bar 2-chains by 3-boundaries in an injective
abelian group. The resulting universal 2-cocycle detects every class in
integral H₂, torsion included. We also record the sole extension property
of injective groups used in the presentation argument.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finsupp

namespace TwoLink.Algebra.Bar

/-- Every element admits a coherent choice of roots. -/
def HasRoots (B : Type) [AddCommGroup B] : Prop :=
  ∀ b : B, ∃ u : ℚ →+ B, u 1 = b

theorem injective_hasRoots (J : ModuleCat ℤ) [Injective J] : HasRoots J := by
  let i := ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
  have : Mono i := (ModuleCat.mono_iff_injective i).mpr
    (show Function.Injective (fun n : ℤ => (n : ℚ)) from Int.cast_injective)
  intro b
  let g := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ J b)
  let u := Injective.factorThru g i
  refine ⟨u.hom.toAddMonoidHom, ?_⟩
  have h := congrArg (fun f => f.hom (1 : ℤ)) (Injective.comp_factorThru g i)
  change u.hom ((1 : ℤ) : ℚ) = (LinearMap.toSpanSingleton ℤ J b) 1 at h
  rw [Int.cast_one, LinearMap.toSpanSingleton_apply_one] at h
  exact h

variable {G : Type} [Group G]

/-- The standard two-cochain identity for trivial coefficients. -/
def Cocycle {B : Type} [AddCommGroup B] (c : G → G → B) : Prop :=
  ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)

theorem universal_cocycle {B : Type} [AddCommGroup B] (l : C₂ G →ₗ[ℤ] B)
    (hl : ∀ x, l (d₃ G x) = 0) :
    Cocycle (fun x y => l (single (x,y) 1)) := by
  intro x y z
  have h := hl (single (x,y,z) 1)
  rw [d₃_single, map_sub, map_add, map_sub] at h
  rw [← sub_eq_zero]
  calc
    _ = -(l (single (y,z) 1) - l (single (x*y,z) 1) +
        l (single (x,y*z) 1) - l (single (x,y) 1)) := by abel
    _ = 0 := by rw [h, neg_zero]

theorem coboundary_factors {B : Type} [AddCommGroup B] (l : C₂ G →ₗ[ℤ] B)
    (b : G → B) (hb : ∀ x y, b x + b y = l (single (x,y) 1) + b (x*y)) :
    l = linearCombination ℤ b ∘ₗ d₂ G := by
  apply lhom_ext
  rintro ⟨x,y⟩ n
  rw [show single (x,y) n = n • single (x,y) (1 : ℤ) by simp]
  rw [map_smul, map_smul]
  congr 1
  rw [LinearMap.comp_apply, d₂_single, map_add, map_sub,
    linearCombination_single, linearCombination_single, linearCombination_single,
    one_smul, one_smul, one_smul, eq_sub_iff_add_eq.mpr (hb x y).symm]
  abel

/-- A sufficient test for *integral* second homology to vanish. -/
theorem h₂_of_splittings (split : ∀ (B : Type) [AddCommGroup B], HasRoots B →
    ∀ c : G → G → B, Cocycle c → ∃ b : G → B, ∀ x y, b x + b y = c x y + b (x*y)) :
    H2Zero G := by
  let R := LinearMap.range (d₃ G)
  let M := ModuleCat.of ℤ (C₂ G ⧸ R)
  let J := Injective.under M
  let j := (Injective.ι M).hom.toAddMonoidHom.toIntLinearMap
  have hj : Function.Injective j := (ModuleCat.mono_iff_injective (Injective.ι M)).mp inferInstance
  let l := j ∘ₗ R.mkQ
  have hl (x : C₃ G) : l (d₃ G x) = 0 := by
    change j (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero R).mpr ⟨x,rfl⟩, map_zero]
  obtain ⟨b,hb⟩ := split J (injective_hasRoots J) _ (universal_cocycle l hl)
  have fac := coboundary_factors l b hb
  have z (a : groupHomology.H2 (Rep.trivial ℤ G ℤ)) : a = 0 := by
    refine groupHomology.H2_induction_on a fun x => (groupHomology.H2π_eq_zero_iff x).mpr ?_
    apply (Submodule.Quotient.mk_eq_zero R).mp
    apply hj
    change l x.val = j 0
    rw [fac, LinearMap.comp_apply, show d₂ G x.val = 0 from x.property, map_zero, map_zero]
  exact ⟨fun a b => (z a).trans (z b).symm⟩

end TwoLink.Algebra.Bar
