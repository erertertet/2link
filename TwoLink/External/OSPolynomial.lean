module

public import TwoLink.External.OSInvariant

/-!
# Ordinary group-ring coefficients

The diagonal of the tower consists of finite group-ring expressions.
Linnell independence makes the coefficient of each actual group
element well-defined in D. This will also read the coefficients in a
single fibre of a Novikov expansion.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function

variable {p : ℕ} {G D : Type} [Group G] [DivisionRing D] {r : Realization p G D}
  {U : Subgroup G} {a b : D}

def groupMap (r : Realization p G D) : MonoidAlgebra (ZMod p) G →+* D :=
  MonoidAlgebra.liftNCRingHom r.k r.ρ r.commute

lemma group_single (r : Realization p G D) (g : G) (c : ZMod p) :
    groupMap r (MonoidAlgebra.single g c) = r.k c * r.ρ g :=
  MonoidAlgebra.liftNCRingHom_single _ _ _ _ _

lemma group_sum (r : Realization p G D) (x : MonoidAlgebra (ZMod p) G) :
    groupMap r x = ∑ g ∈ x.coeff.support, r.k (x.coeff g) * r.ρ g := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x,Finsupp.sum,map_sum]
  simp only [group_single]

theorem group_injective [Fact p.Prime] (hl : r.Linnell) : Injective (groupMap r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x he
  rw [group_sum] at he
  let S := x.coeff.support
  let e := (Fintype.equivFin S).symm
  have ind (i j : Fin (Fintype.card S)) (h : (e i).val * (e j).val⁻¹ ∈ (⊥ : Subgroup G)) :
      i = j := e.injective (Subtype.ext (mul_inv_eq_one.mp h))
  have h := hl.independent ⊥ _ (fun i => (e i).val) (fun i => r.k (x.coeff (e i).val))
    ind (fun _ => scalar_mem _ _ _) ((e.sum_comp (fun g => r.k (x.coeff g.val) * r.ρ g.val)).trans
      ((Finset.sum_attach S (fun g => r.k (x.coeff g) * r.ρ g)).trans he))
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  change x.coeff g = 0
  by_contra hn
  obtain ⟨i,hi⟩ := e.surjective ⟨g,Finsupp.mem_support_iff.mpr hn⟩
  have zero := r.k.injective ((h i).trans (map_zero _).symm)
  rw [hi] at zero
  exact hn zero

def finiteRing (r : Realization p G D) (U : Subgroup G) : Subring D :=
  Subring.closure (Set.range r.k ∪ r.ρ '' (U : Set G))

lemma finite_le {S : Subring D} (h : ∀ c, r.k c ∈ S) (k : ∀ g ∈ U, r.ρ g ∈ S) :
    finiteRing r U ≤ S := by
  apply Subring.closure_le.mpr
  rintro _ (⟨c,rfl⟩|⟨g,hg,rfl⟩)
  · exact h c
  exact k _ hg

lemma finite_scalar (r : Realization p G D) (U : Subgroup G) (c : ZMod p) :
    r.k c ∈ finiteRing r U := Subring.subset_closure (Or.inl ⟨_,rfl⟩)

lemma finite_rho (r : Realization p G D) {g : G} (hg : g ∈ U) : r.ρ g ∈ finiteRing r U :=
  Subring.subset_closure (Or.inr ⟨g,hg,rfl⟩)

def ordinary (r : Realization p G D) (U : Subgroup G) [U.Normal] : Invariant r U where
  ring := finiteRing r U
  inside := fun h => (finite_le (S := (r.divClosure U).toSubring)
    (scalar_mem _ _) (fun _ => rho_mem _) : finiteRing r U ≤ _) h
  scalars := finite_scalar _ _
  atoms _ := finite_rho _
  stable := by
    intro g d h
    have hl : finiteRing r U ≤ (finiteRing r U).comap (conjR r g) :=
      finite_le (fun c => show conjR r g (r.k c) ∈ finiteRing r U by rw [conj_scalar]; exact finite_scalar _ _ _)
        (fun x hx => show conjR r g (r.ρ x) ∈ finiteRing r U by
          rw [conj_rho]
          exact finite_rho r (Subgroup.Normal.conj_mem _ hx g))
    exact hl h

def supported (p : ℕ) (U : Subgroup G) : Subring (MonoidAlgebra (ZMod p) G) where
  carrier := {x | ∀ g ∈ x.coeff.support, g ∈ U}
  zero_mem' := by simp
  one_mem' := by
    intro g hg
    have h : g ∈ (Finsupp.single 1 (1 : ZMod p) : G →₀ ZMod p).support := hg
    have e : g = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    exact e.symm ▸ U.one_mem
  add_mem' {x y} hx hy g hg := by
    change g ∈ (x.coeff + y.coeff).support at hg
    exact (Finset.mem_union.mp (Finsupp.support_add hg)).elim (hx _) (hy _)
  neg_mem' {x} hx g hg := hx _ (by
    rwa [MonoidAlgebra.coeff_neg,Finsupp.support_neg] at hg)
  mul_mem' {x y} hx hy g hg := by
    by_contra h
    apply (Finsupp.mem_support_iff.mp hg)
    rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hn : y.coeff (v⁻¹*g) = 0 := by
      by_contra hn
      have hm := U.mul_mem (hx _ hv) (hy _ (Finsupp.mem_support_iff.mpr hn))
      exact h (by simpa using hm)
    rw [hn,mul_zero]

lemma lift_finite (h : a ∈ finiteRing r U) :
    ∃ x : MonoidAlgebra (ZMod p) G, (∀ g ∈ x.coeff.support, g ∈ U) ∧ groupMap r x = a := by
  have mon (g : G) (hg : g ∈ U) (c : ZMod p) :
      MonoidAlgebra.single g c ∈ supported p U := by
    intro v hv
    have e : v = g := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    exact e.symm ▸ hg
  have le : finiteRing r U ≤ (supported p U).map (groupMap r) := by
    apply finite_le
    · intro c
      exact ⟨_,mon 1 U.one_mem c,by rw [group_single,map_one,mul_one]⟩
    intro g hg
    exact ⟨_,mon g hg 1,by rw [group_single,map_one,one_mul]⟩
  exact le h

lemma diagonal (h : a ∈ finiteRing r U) :
    ∃ (S : Finset G) (c : G → ZMod p), (∀ v ∈ S, v ∈ U) ∧ a = ∑ v ∈ S, r.k (c v) * r.ρ v := by
  obtain ⟨x,hx,rfl⟩ := lift_finite h
  exact ⟨x.coeff.support,x.coeff,hx,group_sum _ _⟩

end TwoLink.Algebra.Published.OS
