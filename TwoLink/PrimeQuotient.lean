module

public import TwoLink.Intertwining
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# One quotient, residually p at every prime

Use the intersection of kernels of maps to finite 2-groups. Under the
meridional homology hypotheses, this subgroup is independent of the
prime. This avoids having to identify the integral lower-central quotients
of the free group with specific torsion-free nilpotent groups.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

variable {G Q : Type} [Group G] [Group Q] {p r : ℕ}

def primeKernel (p : ℕ) (G : Type) [Group G] : Subgroup G where
  carrier := {x | ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
    ∀ f : G →* Q, f x = 1}
  one_mem' := by intro Q _ _ _ f; exact map_one f
  mul_mem' := by
    intro x y h k Q _ _ hq f
    rw [map_mul, h Q hq f, k Q hq f, mul_one]
  inv_mem' := by
    intro x h Q _ _ hq f
    rw [map_inv, h Q hq f, inv_one]

instance primeKernel_normal (p : ℕ) (G : Type) [Group G] : (primeKernel p G).Normal where
  conj_mem x hx y := by
    intro Q _ _ hq f
    rw [map_mul, map_mul, map_inv, hx _ hq f, mul_one, mul_inv_cancel]

theorem primeKernel_le (h : ResiduallyP p Q) (f : G →* Q) : primeKernel p G ≤ f.ker := by
  intro x hx
  by_contra hn
  obtain ⟨L,_,_,hl,a,ha⟩ := h (f x) hn
  exact ha (hx _ hl (a.comp f))

theorem primeKernel_eq [Fact p.Prime] [Fact r.Prime] {m : ℕ} {μ : Fin m → G}
    (hab : AbelianBasis μ) (h₂ : H2Zero G) : primeKernel p G = primeKernel r G := by
  have le (p r : ℕ) [Fact p.Prime] [Fact r.Prime] : primeKernel p G ≤ primeKernel r G := by
    intro x hx Q _ _ hq f
    obtain ⟨X,_,_,d,a,ha⟩ := detect_by_triangular hab h₂ hq f
    exact ha (primeKernel_le (Triangular.residuallyP d p) a hx)
  exact le_antisymm (le _ _) (le _ _)

/-- The same quotient will be used for both 2-power and 3-power covers. -/
abbrev PrimeQuotient (G : Type) [Group G] := G ⧸ primeKernel 2 G

def primeProjection (G : Type) [Group G] : G →* PrimeQuotient G :=
  QuotientGroup.mk' _

theorem primeProjection_surjective (G : Type) [Group G] :
    Function.Surjective (primeProjection G) := QuotientGroup.mk'_surjective _

theorem primeQuotient_residuallyP [Fact p.Prime] {m : ℕ} {μ : Fin m → G}
    (hab : AbelianBasis μ) (h₂ : H2Zero G) : ResiduallyP p (PrimeQuotient G) := by
  intro y hy
  obtain ⟨x,rfl⟩ := primeProjection_surjective G y
  have hn : x ∉ primeKernel p G := by
    rw [primeKernel_eq (r := 2) hab h₂]
    exact fun h => hy ((QuotientGroup.eq_one_iff _).mpr h)
  change ¬ ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → ∀ f : G →* Q, f x = 1 at hn
  push Not at hn
  obtain ⟨L,_,_,hl,f,hf⟩ := hn
  have hk : primeKernel 2 G ≤ f.ker := by
    rw [primeKernel_eq (r := p) hab h₂]
    exact fun z hz => hz _ hl f
  exact ⟨L,inferInstance,inferInstance,hl,QuotientGroup.lift _ f hk,hf⟩

def primeMark {m : ℕ} (μ : Fin m → G) : FreeGroup (Fin m) →* PrimeQuotient G :=
  (primeProjection G).comp (FreeGroup.lift μ)

theorem primeMark_compare [Fact p.Prime] {m : ℕ} {μ : Fin m → G}
    (hab : AbelianBasis μ) (h₂ : H2Zero G) : PComparison p (primeMark μ) := by
  intro K _ _ hk
  have := hk.isNilpotent
  constructor
  · intro f g he
    have eq : f.comp (primeProjection G) = g.comp (primeProjection G) := by
      apply (nilpotent_eval hab h₂ K).1
      funext i
      have h := DFunLike.congr_fun he (FreeGroup.of i)
      simpa only [primeMark, MonoidHom.comp_apply, FreeGroup.lift_apply_of] using h
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := primeProjection_surjective G y
    exact DFunLike.congr_fun eq x
  · intro u
    obtain ⟨a,ha⟩ := (nilpotent_eval hab h₂ K).2 (fun i => u (FreeGroup.of i))
    have hn : primeKernel 2 G ≤ a.ker := by
      rw [primeKernel_eq (r := p) hab h₂]
      exact fun x hx => hx K hk a
    refine ⟨QuotientGroup.lift _ a hn, FreeGroup.ext_hom _ _ fun i => ?_⟩
    change a (FreeGroup.lift μ (FreeGroup.of i)) = _
    rw [FreeGroup.lift_apply_of]
    exact congrFun ha i

theorem integer_residuallyP (p : ℕ) [Fact p.Prime] : ResiduallyP p (Multiplicative ℤ) := by
  intro x hx
  obtain ⟨e,q,hq,_⟩ := reduce_height (χ := MonoidHom.id _) p (v := x) hx
  exact ⟨ModChar (p^e), inferInstance, inferInstance, IsPGroup.of_card (card_modChar _), q, hq⟩

theorem freeAb_residuallyP (p : ℕ) [Fact p.Prime] (I : Type) :
    ResiduallyP p (Group.Abelianization (FreeGroup I)) := by
  change ResiduallyP p (FreeCommGroup I)
  intro x hx
  let e : FreeCommGroup I ≃* Multiplicative (FreeAddCommGroup I) :=
    FreeCommGroup.freeCommGroupEquivMultiplicative
  obtain ⟨i,hi⟩ : ∃ i, FreeAddCommGroup.coeff i (e x).toAdd ≠ 0 := by
    by_contra! h
    apply hx
    apply e.injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    apply (FreeAddCommGroup.equivFinsupp I).injective
    rw [toAdd_one, map_zero]
    exact Finsupp.ext h
  let a := (FreeAddCommGroup.coeff i).toMultiplicative.comp e.toMonoidHom
  obtain ⟨T,_,_,ht,f,hf⟩ := integer_residuallyP p (a x)
    (fun h => hi (congrArg Multiplicative.toAdd h))
  exact ⟨T,inferInstance,inferInstance,ht,f.comp a,hf⟩

theorem primeProjection_abelianization {m : ℕ} {μ : Fin m → G} (hab : AbelianBasis μ) :
    Function.Bijective (Group.Abelianization.map (primeProjection G)) := by
  let e := MulEquiv.ofBijective (Group.Abelianization.map (FreeGroup.lift μ)) hab
  have hk : primeKernel 2 G ≤ (Group.Abelianization.of : G →* _).ker := by
    have h := primeKernel_le (freeAb_residuallyP 2 (Fin m))
      (e.symm.toMonoidHom.comp Group.Abelianization.of)
    intro x hx
    exact e.symm.injective ((MonoidHom.mem_ker.mp (h hx)).trans (map_one e.symm).symm)
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, ← Group.Abelianization.map_ker_eq_ker_map _
      (primeProjection_surjective G), Subgroup.map_eq_bot_iff]
    simpa only [primeProjection, QuotientGroup.ker_mk'] using hk
  · intro y
    obtain ⟨u,rfl⟩ := Group.Abelianization.surjective_of _ y
    obtain ⟨x,rfl⟩ := primeProjection_surjective G u
    exact ⟨Group.Abelianization.of x,rfl⟩

theorem primeMark_abelianization {m : ℕ} {μ : Fin m → G} (hab : AbelianBasis μ) :
    Function.Bijective (Group.Abelianization.map (primeMark μ)) := by
  rw [primeMark, ← Group.Abelianization.map_comp]
  exact (primeProjection_abelianization hab).comp hab

end TwoLink.Algebra
