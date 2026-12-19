module

public import TwoLink.ParafreeProof.Novikov

/-!
# Column coefficients of the regular matrix

Right multiplication in a row indexed by a group element and a matrix
index, reindexed by the finite support of each polynomial.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Fox

open scoped Classical

variable {p : ℕ} {G I : Type} [Group G] [Fintype I] [DecidableEq I]

lemma col_eval (A : Block p G I) (v : G × I) (c : G × I → ZMod p) :
    ∑ᶠ u, c u * entry A u v =
      ∑ i : I, ∑ e ∈ (A i).support, if e.2 = v.2 then c (v.1*e.1⁻¹,i) * A i e else 0 := by
  let F (u : G × I) (i : I) := if u.2 = i then c u * entry A u v else 0
  have fin (i : I) : Function.HasFiniteSupport (fun u => F u i) := by
    apply (entry_col_finite A v).subset
    intro u hu he
    exact hu (by simp [F,show entry A u v = 0 from he])
  have eq (u : G × I) : c u * entry A u v = ∑ i, F u i := by simp [F]
  rw [finsum_congr eq,finsum_sum_comm Finset.univ F (fun i _ => fin i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let σ := Equiv.swap v.2 i
  let e := Equiv.prodCongr ((Equiv.inv G).trans (Equiv.mulLeft v.1)) σ
  rw [← finsum_comp_equiv e]
  have he (u : G × I) :
      F (e u) i = if u.2 = v.2 then c (v.1*u.1⁻¹,i) * A i u else 0 := by
    change (if σ u.2 = i then c (v.1*u.1⁻¹,σ u.2) *
      A (σ u.2) ((v.1*u.1⁻¹)⁻¹*v.1,v.2) else 0) = _
    have hs : σ v.2 = i := Equiv.swap_apply_left _ _
    by_cases h : u.2 = v.2
    · rw [ite_eq_left h,show σ u.2 = i from (congrArg σ h).trans hs]
      simp [← h]
    have h' : σ u.2 ≠ i := fun t => h (σ.injective (t.trans hs.symm))
    simp [h,h']
  rw [finsum_congr he]
  apply finsum_eq_sum_of_support_subset
  exact fun a ha => Finsupp.mem_support_iff.mpr fun h => ha (by simp [h])

end TwoLink.Algebra.Fox
