module

public import TwoLink.External.OSChange
public import TwoLink.External.Novikov

/-!
# One denominator for every ordered model of a quotient

Fix a surjection π solely to name the cosets. An ordered realization of
the quotient can take values in any ordered abelian group and need not be
surjective. Transfer its order back to the fixed quotient. The same two
finite polynomials then clear the denominator for all realizations.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries Crossed

variable {p : ℕ} {G D P Q : Type} [Group G] [DivisionRing D] [CommGroup P] [CommGroup Q]
  {U V : Subgroup G} {r : Realization p G D} {d : D}
  {π : U →* P} {τ : U →* Q}

lemma same_cosets (h : kernel τ = kernel π) (u v : U) : τ u = τ v ↔ π u = π v := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← mem_kernel,h,mem_kernel,map_mul,map_inv,
    mul_inv_eq_one]

def regrade (hp : Surjective π) (τ : U →* Q) (h : kernel τ = kernel π) : P →* Q :=
  MonoidHom.mk' (fun w => τ (surjInv hp w)) fun u v => by
    rw [← map_mul,same_cosets h,surjInv_eq hp,map_mul,surjInv_eq hp,surjInv_eq hp]

lemma regrade_apply (hp : Surjective π) (h : kernel τ = kernel π) (u : U) :
    regrade hp τ h (π u) = τ u :=
  (same_cosets h _ _).mpr (surjInv_eq hp _)

lemma regrade_injective (hp : Surjective π) (h : kernel τ = kernel π) :
    Injective (regrade hp τ h) := by
  intro u v he
  exact (surjInv_eq hp u).symm.trans
    (((same_cosets h _ _).mp he).trans (surjInv_eq hp v))

variable [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]

lemma expand_crossed (hl : r.Linnell) (hp : Surjective π) (h : kernel τ = kernel π)
    (x : crossed r π) :
    expand r τ (eval r π x) =
      ∑ w ∈ (coeff x).support, mon (regrade hp τ h w) (coeff x w) := by
  rw [eval_sum,expand_sum hl _ _ _ (fun w _ => (piece x w).inside)]
  refine Finset.sum_congr rfl fun w _ => expand_piece hl ?_
  rw [Piece.iff_at (surjInv hp w) (show τ _ = regrade hp τ h w from rfl),h]
  exact (Piece.iff_at _ (surjInv_eq hp w)).mp (piece x w)

lemma read_crossed (hl : r.Linnell) (hp : Surjective π) (h : kernel τ = kernel π)
    (x : crossed r π) (u : P) :
    (expand r τ (eval r π x)).val (regrade hp τ h u) = coeff x u := by
  rw [expand_crossed hl hp h,sum_value]
  simp only [coeff_mon,(regrade_injective hp h).eq_iff,Finset.sum_ite_eq]
  split
  · rfl
  exact (Finsupp.notMem_support_iff.mp (by assumption)).symm

/-- Reindex the coefficient equation without changing its two finite
polynomials. -/
lemma clear_all (hl : r.Linnell) (hp : Surjective π) (h : kernel τ = kernel π)
    (hd : d ∈ r.divClosure U) (x y : crossed r π) (he : d * eval r π y = eval r π x)
    (u : P) :
    (∑ v ∈ (coeff y).support, (expand r τ d).val (regrade hp τ h (u*v⁻¹)) * coeff y v)
      = coeff x u := by
  rw [← read_crossed hl hp h x u,← he,expand_mul hl τ hd (member y),
    expand_crossed hl hp h,Finset.mul_sum,sum_value]
  exact Finset.sum_congr rfl fun v _ => by rw [coeff_mul_mon,map_mul,map_inv]

/-- A leading coefficient with the section factor removed. -/
def leading (r : Realization p G D) (π : U →* P) (hp : Surjective π) (d : D) : Set D :=
  {a | ∃ (Q : Type) (_ : CommGroup Q) (_ : LinearOrder Q) (_ : MulLeftMono Q)
      (_ : MulRightMono Q) (τ : U →* Q) (h : kernel τ = kernel π) (u : P),
      First (expand r τ d) (regrade hp τ h u) ∧
      a = (expand r τ d).val (regrade hp τ h u) * r.ρ ((surjInv hp u : U) : G)⁻¹}

theorem common (hl : r.Linnell) (hp : Surjective π) (hd : d ∈ r.divClosure U) :
    Ordered.CommonFraction (leading r π hp d) := by
  obtain ⟨x,y,hy,he⟩ := clear hl π hd
  have hn : coeff y ≠ 0 := fun eq => hy (Crossed.ext fun q => congrArg (fun f : P →₀ D => f q) eq)
  refine ⟨P,inferInstance,coeff x,coeff y,fun u => r.ρ (surjInv hp u : U),hn,?_⟩
  rintro _ ⟨L,grp,ord,ml,mr,σ,h,u,hfirst,rfl⟩
  let j := regrade hp σ h
  let _ := LinearOrder.lift' j (regrade_injective hp h)
  have left : MulLeftStrictMono P := by
    constructor
    intro a b c hbc
    change j b < j c at hbc
    change j (a*b) < j (a*c)
    rw [map_mul,map_mul]
    exact mul_lt_mul_right hbc _
  have right : MulRightStrictMono P := by
    constructor
    intro a b c hbc
    change j b < j c at hbc
    change j (b*a) < j (c*a)
    rw [map_mul,map_mul]
    exact mul_lt_mul_left hbc _
  refine ⟨inferInstance,left,right,fun v => (expand r σ d).val (j v),u,hfirst.1,
    fun v hv => hfirst.2 _ hv,clear_all hl hp h hd x y he,?_⟩
  rw [map_inv]

end TwoLink.Algebra.Published.OS
