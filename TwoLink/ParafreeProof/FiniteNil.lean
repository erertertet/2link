module

public import TwoLink.ParafreeProof.Cover
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finite p-group images of finitely generated nilpotent groups

A maximal normal subgroup avoiding g gives a quotient in which every
nontrivial normal subgroup contains the image of g. Its center is torsion.
A finitely generated nilpotent group with torsion center is finite, by
induction on central quotients. Only one prime can divide its order.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.NilFinite

open Subgroup

variable {G : Type} [Group G]

/-- Lift a central element of the quotient by the center. If central elements
have finite order, some positive power of this lift is central. -/
theorem central_power [Group.FG G] (tors : ∀ x ∈ center G, IsOfFinOrder x)
    {y : G} (hy : QuotientGroup.mk' (center G) y ∈ center (G ⧸ center G)) :
    ∃ k : ℕ, 0 < k ∧ y^k ∈ center G := by
  classical
  let c (x : G) := x*y*x⁻¹*y⁻¹
  have hc (x : G) : c x ∈ center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    let q := QuotientGroup.mk' (center G)
    change q (c x) = 1
    simp only [c,map_mul,map_inv]
    rw [mem_center_iff.mp hy (q x),mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let k := ∏ x ∈ fin.toFinset, orderOf (c x)
  refine ⟨k,Finset.prod_pos fun x _ => (tors _ (hc x)).orderOf_pos,?_⟩
  have gen : (⊤ : Subgroup G) ≤ centralizer {y^k} := by
    rw [← hS,Subgroup.closure_le]
    intro x hx
    have hd : orderOf (c x) ∣ k :=
      Finset.dvd_prod_of_mem _ (fin.mem_toFinset.mpr hx)
    have he : Commute y (c x) := mem_center_iff.mp (hc x) y
    have e : x * y^k * x⁻¹ = y^k := by
      rw [← conj_pow,show x*y*x⁻¹ = c x * y from (inv_mul_cancel_right _ _).symm,
        he.symm.mul_pow,orderOf_dvd_iff_pow_eq_one.mp hd,one_mul]
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp e)
  exact mem_center_iff.mpr fun _ => mem_centralizer_singleton_iff.mp (gen (mem_top _))

theorem finite_of_torsion_center [Group.IsNilpotent G] [Group.FG G]
    (tors : ∀ x ∈ center G, IsOfFinOrder x) : Finite G := by
  revert tors
  apply Group.nilpotent_center_quotient_ind
    (P := fun A _ _ => ∀ [Group.FG A], (∀ x ∈ center A, IsOfFinOrder x) → Finite A) G
  · intro A _ _ _
    infer_instance
  · intro A _ _ ih _ hA
    have fin : Finite (A ⧸ center A) := by
      apply ih
      intro v hv
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (center A) v
      obtain ⟨k,hk,he⟩ := central_power hA hv
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by
        rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr he⟩
    have : (center A).FiniteIndex := finiteIndex_of_finite_quotient
    let _ := centerCommGroup A
    have finZ : Finite (center A) := CommGroup.finite_of_fg_isMulTorsion _ (by
      intro z
      obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hA z z.property)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext he⟩)
    obtain ⟨t,ht⟩ := QuotientGroup.mk'_surjective (center A) |>.hasRightInverse
    let s : Section (center A) := ⟨t,ht⟩
    exact Finite.of_injective s.coordinates s.coordinates.injective

/-- The quotient by a maximal normal subgroup avoiding the point has
the indicated minimality property. -/
theorem minimal_quotient {x : G} (hx : x ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), QuotientGroup.mk' N x ≠ 1 ∧
      ∀ B : Subgroup (G ⧸ N), B.Normal → B ≠ ⊥ → QuotientGroup.mk' N x ∈ B := by
  let S := {N : Subgroup G | N.Normal ∧ x ∉ N}
  have ub (T : Set (Subgroup G)) (hT : T ⊆ S) (chain : IsChain (· ≤ ·) T)
      (y : Subgroup G) (hy : y ∈ T) : ∃ U ∈ S, ∀ z ∈ T, z ≤ U := by
    have mem := fun {a : G} => mem_sSup_of_directedOn (x := a) ⟨y,hy⟩ chain.directedOn
    refine ⟨sSup T,⟨⟨?_⟩,?_⟩,fun _ hz => le_sSup hz⟩
    · intro u hu g
      obtain ⟨B,hB,h⟩ := mem.mp hu
      exact le_sSup hB ((hT hB).1.conj_mem _ h g)
    · intro he
      obtain ⟨B,hB,h⟩ := mem.mp he
      exact (hT hB).2 h
  obtain ⟨N,_,⟨hN,hn⟩,maxN⟩ := zorn_le_nonempty₀ S ub ⊥ ⟨inferInstance,hx⟩
  let q := QuotientGroup.mk' N
  refine ⟨N,hN,fun h => hn ((QuotientGroup.eq_one_iff _).mp h),?_⟩
  intro B hb hne
  by_contra homit
  have le : N ≤ B.comap q := by
    intro g hg
    rw [mem_comap,show q g = 1 from (QuotientGroup.eq_one_iff _).mpr hg]
    exact B.one_mem
  have rev : B.comap q ≤ N := maxN (show B.comap q ∈ S from ⟨inferInstance,homit⟩) le
  apply hne
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N z
  exact (QuotientGroup.eq_one_iff _).mpr (rev (show v ∈ B.comap q from hz))

theorem center_torsion {x : G} (hx : x ≠ 1)
    (h : ∀ B : Subgroup G, B.Normal → B ≠ ⊥ → x ∈ B) :
    ∀ y ∈ center G, IsOfFinOrder y := by
  intro y hy
  by_contra hn
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr hn
  have pow (n : ℤ) (hn : n ≠ 0) : x ∈ zpowers (y^n) := by
    have hc : zpowers (y^n) ≤ center G := zpowers_le.mpr ((center G).zpow_mem hy n)
    apply h _ (normal_of_le_center hc)
    intro he
    have hz : y^n ∈ (⊥ : Subgroup G) := he ▸ mem_zpowers (y^n)
    exact hn (inj ((mem_bot.mp hz).trans (zpow_zero y).symm))
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (pow 1 one_ne_zero)
  rw [zpow_one] at hk
  have kn : k ≠ 0 := by rintro rfl; exact hx (hk.symm.trans (zpow_zero _))
  obtain ⟨l,hl⟩ := mem_zpowers_iff.mp (pow (k.natAbs+1) (by omega))
  rw [← zpow_mul] at hl
  have hd : (k.natAbs:ℤ)+1 ∣ k := ⟨l,(inj (hl.trans hk.symm)).symm⟩
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr kn) (Int.natAbs_dvd_natAbs.mpr hd)
  omega

theorem prime_power [Finite G] [Group.IsNilpotent G] {x : G} (hx : x ≠ 1)
    (h : ∀ B : Subgroup G, B.Normal → B ≠ ⊥ → x ∈ B) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  have ho : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have uniq {d : ℕ} (hd : d.Prime) (dvd : d ∣ Nat.card G) : orderOf x = d := by
    obtain ⟨B,card,normal⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card dvd
    have hne : B ≠ ⊥ := by rintro rfl; simp [hd.ne_one.symm] at card
    exact ((Nat.dvd_prime hd).mp (card ▸ B.orderOf_dvd_natCard (h _ normal hne))).resolve_left ho
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd ho
  have hpx := uniq hp (hp'.trans (orderOf_dvd_natCard x))
  exact ⟨p,hp,IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    (fun hq hd => (uniq hq hd).symm.trans hpx))⟩

theorem detect [Group.FG G] [Group.IsNilpotent G] {x : G} (hx : x ≠ 1) :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Type) (_ : Group Q) (_ : Finite Q),
      IsPGroup p Q ∧ ∃ f : G →* Q, f x ≠ 1 := by
  obtain ⟨N,_,hn,h⟩ := minimal_quotient hx
  have := finite_of_torsion_center (center_torsion hn h)
  obtain ⟨p,hp,hQ⟩ := prime_power hn h
  exact ⟨p,hp,G ⧸ N,inferInstance,inferInstance,hQ,QuotientGroup.mk' N,hn⟩

/-- Finite test groups also suffice to prove Hopficity. -/
theorem hopfian [Group.FG G] [Group.IsNilpotent G] {f : G →* G}
    (hf : Function.Surjective f) : Function.Injective f := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro x hx
  rw [mem_bot]
  by_contra hn
  obtain ⟨_,_,Q,_,_,_,a,ha⟩ := detect hn
  have : Finite (G →* Q) := finite_hom_of_fg
  let c (g : G →* Q) := g.comp f
  have hc : Function.Injective c := by
    intro g h e
    apply MonoidHom.ext
    intro y
    obtain ⟨u,rfl⟩ := hf y
    exact DFunLike.congr_fun e u
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective hc) a
  apply ha
  rw [← hb]
  exact (congrArg b (MonoidHom.mem_ker.mp hx)).trans (map_one _)

end TwoLink.Algebra.NilFinite
