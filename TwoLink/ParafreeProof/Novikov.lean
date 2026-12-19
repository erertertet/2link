module

public import TwoLink.ParafreeProof.Coset

/-!
# Novikov coefficients and finite truncation

Write a square matrix on k[G]^Y in the regular basis G × Y.
For H normal of finite index, Section.coordinates reindexes this as
H × ((G/H) × Y). A left inverse is specified row by row, with each
entry the actual convolution coefficient. Only products in which the
second factor is a group-ring matrix are needed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Fox

open scoped Classical

open Gradient

variable {G Y : Type} [Group G] {p : ℕ} {H : Subgroup G} [H.Normal]

/-- Regular matrix of right multiplication. -/
def entry (A : Block p G Y) (u v : G × Y) := A u.2 (u.1⁻¹*v.1,v.2)

lemma entry_finite (A : Block p G Y) (u : G × Y) :
    Function.HasFiniteSupport (entry A u) := by
  apply ((A u.2).support.finite_toSet.image (fun v => (u.1*v.1,v.2))).subset
  intro v hv
  exact ⟨(u.1⁻¹*v.1,v.2),Finsupp.mem_support_iff.mpr hv,by simp⟩

lemma entry_col_finite [Finite Y] (A : Block p G Y) (v : G × Y) :
    Function.HasFiniteSupport (fun u => entry A u v) := by
  apply (Set.finite_iUnion (fun i : Y => (A i).support.finite_toSet.image
    (fun a => (v.1*a.1⁻¹,i)))).subset
  intro u hu
  apply Set.mem_iUnion.mpr
  exact ⟨u.2,(u.1⁻¹*v.1,v.2),Finsupp.mem_support_iff.mpr hu,by simp⟩

lemma row_eval (A : Block p G Y) (u : G × Y) (f : G × Y → ZMod p) :
    ∑ᶠ v, entry A u v * f v = pair (A u.2) (fun a => f (u.1*a.1,a.2)) := by
  let e : G × Y ≃ G × Y := Equiv.prodCongr (Equiv.mulLeft u.1) (Equiv.refl _)
  rw [← finsum_comp_equiv e]
  change (∑ᶠ a : G × Y, A u.2 (u.1⁻¹ * (u.1*a.1),a.2) * f (u.1*a.1,a.2)) = _
  simp only [inv_mul_cancel_left,Prod.mk.eta]
  apply finsum_eq_sum_of_support_subset (s := (A u.2).support)
  intro a ha
  exact Finsupp.mem_support_iff.mpr fun h => ha (by simp [h])

lemma spread [Finite Y] [H.FiniteIndex] (A : Block p G Y) (s : Section H)
    (ξ : H →* Multiplicative ℤ) :
    ∃ M : ℤ, ∀ u v, entry A u v ≠ 0 → s.height ξ v ≤ s.height ξ u + M := by
  let steps := ⋃ i : Y, (↑(A i).support : Set (G × Y))
  have fin : steps.Finite := Set.finite_iUnion fun _ => Finset.finite_toSet _
  obtain ⟨M,hm⟩ := ((Set.finite_univ (α := G ⧸ H) |>.prod fin).image
    (fun r => ht ξ (s.jump r.1 r.2.1))).bddAbove
  refine ⟨M,fun u v he => ?_⟩
  rw [s.displacement ξ u v]
  apply add_le_add_right
  exact hm ⟨(QuotientGroup.mk' H u.1,(u.1⁻¹*v.1,v.2)),
    ⟨Set.mem_univ _,Set.mem_iUnion.mpr ⟨u.2,Finsupp.mem_support_iff.mpr he⟩⟩,rfl⟩

/-- One row of an inverse over the Novikov ring with support finite
*above* each cutoff, i.e. over N_{-ξ}. The sum in the coefficient
equation is finite by entry_col_finite. -/
def InverseRows (A : Block p G Y) (s : Section H) (ξ : H →* Multiplicative ℤ) : Prop :=
  ∀ z : G × Y, ∃ c : G × Y → ZMod p,
    (∀ M : ℤ, {u | c u ≠ 0 ∧ M ≤ s.height ξ u}.Finite) ∧
    ∀ v, (∑ᶠ u, c u * entry A u v) = (if v = z then 1 else 0)

variable [Finite Y] [H.FiniteIndex] {A : Block p G Y} {s : Section H}
  {ξ : H →* Multiplicative ℤ}

theorem InverseRows.truncate (h : InverseRows A s ξ) (z : G × Y) :
    ∃ (c : G × Y → ZMod p) (S : Finset (G × Y)),
      ∀ v, 0 ≤ s.height ξ v → (∑ u ∈ S, c u * entry A u v) = (if v = z then 1 else 0) := by
  classical
  obtain ⟨M,hm⟩ := spread A s ξ
  obtain ⟨c,fin,hc⟩ := h z
  refine ⟨c,(fin (-M)).toFinset,fun v hv => ?_⟩
  rw [← hc]
  symm
  apply finsum_eq_sum_of_support_subset
  intro u hu
  have he : c u * entry A u v ≠ 0 := hu
  have hn : entry A u v ≠ 0 := fun ht => he (by rw [ht,mul_zero])
  have := hm _ _ hn
  exact (fin _).mem_toFinset.mpr ⟨fun ht => he (by rw [ht,zero_mul]),by omega⟩

/-- The restricted matrix cannot kill a nonzero column supported on the
nonnegative side. We use a finite row truncation for each coordinate. -/
theorem InverseRows.detect (h : InverseRows A s ξ) (f : G × Y → ZMod p)
    (hv : ∀ v, s.height ξ v < 0 → f v = 0)
    (kill : ∀ u : G × Y, pair (A u.2) (fun a => f (u.1*a.1,a.2)) = 0) (z : G × Y) :
    f z = 0 := by
  classical
  obtain ⟨c,S,hc⟩ := h.truncate z
  let r (v u : G × Y) := c u * (entry A u v * f v)
  have hr (v : G × Y) : (∑ u ∈ S, r v u) = (if v = z then 1 else 0) * f v := by
    simp only [r,← mul_assoc,← Finset.sum_mul]
    by_cases he : 0 ≤ s.height ξ v
    · rw [hc _ he]
    · rw [hv _ (lt_of_not_ge he),mul_zero,mul_zero]
  have fin (u : G × Y) : Function.HasFiniteSupport (fun v => r v u) := by
    apply (entry_finite A u).subset
    exact fun v hne he => hne (by simp [r,show entry A u v = 0 from he])
  have row (u : G × Y) : ∑ᶠ v, r v u = 0 := by
    unfold r
    have he : Function.HasFiniteSupport (fun v => entry A u v * f v) := by
      apply (entry_finite A u).subset
      exact fun v hne e => hne (by simp [show entry A u v = 0 from e])
    rw [← mul_finsum' _ _ he,row_eval,kill,mul_zero]
  calc
    f z = ∑ᶠ v, (if v = z then 1 else 0) * f v := by
      rw [finsum_eq_single _ z (fun a ha => by simp [ha])]
      simp
    _ = ∑ᶠ v, ∑ u ∈ S, r v u := finsum_congr fun v => (hr v).symm
    _ = ∑ u ∈ S, ∑ᶠ v, r v u := finsum_sum_comm S r fun u _ => fin u
    _ = 0 := Finset.sum_eq_zero fun u _ => row u

end TwoLink.Algebra.Fox
