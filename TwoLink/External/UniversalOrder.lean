module

public import TwoLink.ResidualP
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Algebra.Field.ZMod

/-!
# A bi-order from residual p for every prime

A finite set can first be tested in a finite p-group of minimal order.
The images all lie in one central group of order p. For p sufficiently
large we can rescale this test and lift to small integers without
breaking any multiplication equation on the set. Recursively applying
this construction to ties gives consistent signs on the finite set.
An ultrafilter then yields a positive cone on the whole group.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.ResidualOrder

open scoped Classical
open Filter

variable {G : Type} [Group G] {p : ℕ}

lemma central_test [Fact p.Prime] (sep : ResiduallyP p G)
    (S : Finset G) (hs : ∃ x ∈ S, x ≠ 1) :
    ∃ f : G → ZMod p, (∃ x ∈ S, f x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → f (x*y) = f x + f y) ∧
      (∀ x ∈ S, ∀ y ∈ S, IsConj x y → f x = f y) := by
  let D (n : ℕ) := ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
    IsPGroup p Q ∧ Nat.card Q = n ∧ ∃ (f : G →* Q) (x : G), x ∈ S ∧ f x ≠ 1
  have hex : ∃ n, D n := by
    obtain ⟨x,hx,hn⟩ := hs
    obtain ⟨Q,_,_,hQ,f,hf⟩ := sep _ hn
    exact ⟨_,Q,inferInstance,inferInstance,hQ,rfl,f,x,hx,hf⟩
  obtain ⟨Q,_,_,hQ,hmin,f,x,hx,hxn⟩ := Nat.find_spec hex
  have : Nontrivial Q := ⟨_,_,hxn⟩
  obtain ⟨Z,hZ,hcard⟩ := central_order_p hQ
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  let q := QuotientGroup.mk' Z
  have lt : Nat.card (Q ⧸ Z) < Nat.find hex := by
    rw [← hmin,← Z.index_mul_card,hcard,← Subgroup.index_eq_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Z.index_ne_zero) (Fact.out : p.Prime).one_lt
  have hz (g : G) (hg : g ∈ S) : f g ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra he
    exact Nat.find_min hex lt ⟨_,inferInstance,inferInstance,hQ.to_quotient Z,rfl,
      q.comp f,g,hg,he⟩
  let e := mulEquivOfPrimeCardEq hcard (card_modChar p)
  let a (g : G) : Z := if hg : g ∈ S then ⟨f g,hz g hg⟩ else 1
  have ha (g : G) (hg : g ∈ S) : (a g).val = f g := by simp [a,hg]
  refine ⟨fun g => (e (a g)).toAdd,⟨x,hx,?_⟩,?_,?_⟩
  · intro h
    have he : e (a x) = e 1 := by rw [map_one]; exact h
    exact hxn ((ha x hx).symm.trans (congrArg Subtype.val (e.injective he)))
  · intro g hg k hk h
    have he : a (g*k) = a g * a k := by
      apply Subtype.ext
      rw [ha _ h,Subgroup.coe_mul,ha g hg,ha k hk,map_mul]
    dsimp only
    rw [he,map_mul]
    rfl
  · intro g hg k hk h
    obtain ⟨u,rfl⟩ := isConj_iff.mp h
    have he : a g = a (u*g*u⁻¹) := by
      apply Subtype.ext
      rw [ha g hg,ha _ hk,map_mul,map_mul,map_inv,
        Subgroup.mem_center_iff.mp (hZ (hz g hg)) (f u),mul_inv_cancel_right]
    dsimp only
    rw [he]

omit [Group G] in
lemma small_lift {S : Finset G} [Fact p.Prime] (hp : 3 ^ S.card < p) (f : G → ZMod p) :
    ∃ (w : G → ℤ) (u : ZMod p), u ≠ 0 ∧ (∀ g, (w g : ZMod p) = u * f g) ∧
      ∀ g ∈ S, -(p : ℤ) < 3 * w g ∧ 3 * w g < p := by
  let bins (u : ZMod p) (x : S) : Fin 3 :=
    ⟨3 * (u * f x).val / p,Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos |>.mpr
      (by have := ZMod.val_lt (u * f x); omega)⟩
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bins
    (by simpa [Fintype.card_fun,ZMod.card] using hp)
  refine ⟨fun g => ((u * f g).val : ℤ) - (v * f g).val,u-v,sub_ne_zero.mpr huv,?_,?_⟩
  · intro g
    simp [sub_mul]
  intro g hg
  have eq : 3 * (u * f g).val / p = 3 * (v * f g).val / p :=
    congrArg Fin.val (congrFun he ⟨g,hg⟩)
  have q (x : ℕ) : x / p * p ≤ x ∧ x < x / p * p + p :=
    ⟨Nat.div_mul_le_self _ _,by
      have h := Nat.mod_add_div x p
      rw [Nat.mul_comm p] at h
      have := Nat.mod_lt x (Fact.out : p.Prime).pos
      omega⟩
  have h1 := q (3 * (u * f g).val)
  rw [eq] at h1
  have h2 := q (3 * (v * f g).val)
  dsimp only
  omega

lemma weights (sep : ∀ q : ℕ, q.Prime → ResiduallyP q G)
    (S : Finset G) (hs : ∃ x ∈ S, x ≠ 1) :
    ∃ w : G → ℤ, (∃ x ∈ S, w x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → w (x*y) = w x + w y) ∧
      (∀ x ∈ S, ∀ y ∈ S, IsConj x y → w x = w y) := by
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (3 ^ S.card + 1)
  have : Fact q.Prime := ⟨pr⟩
  obtain ⟨f,⟨x,hx,hn⟩,prod,conj⟩ := central_test (sep q pr) S hs
  obtain ⟨w,u,hu,hw,small⟩ := small_lift (S := S) hq f
  refine ⟨w,⟨x,hx,?_⟩,?_,?_⟩
  · intro h
    exact mul_ne_zero hu hn (by rw [← hw,h,Int.cast_zero])
  · intro a ha b hb h
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := q)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_add,hw,hw,hw,prod a ha b hb h,mul_add,sub_self]
    · have := small a ha
      have := small b hb
      have := small (a*b) h
      omega
  · intro a ha b hb h
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := q)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,hw,hw,conj a ha b hb h,sub_self]
    · have := small a ha
      have := small b hb
      omega

structure Signs (S : Finset G) (P : G → Prop) : Prop where
  one : ¬ P 1
  inv : ∀ x ∈ S, x⁻¹ ∈ S → x ≠ 1 → (P x ↔ ¬ P x⁻¹)
  mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → P x → P y → P (x*y)
  conj : ∀ x ∈ S, ∀ y ∈ S, IsConj x y → P x → P y

lemma finite_signs (sep : ∀ q : ℕ, q.Prime → ResiduallyP q G)
    (S : Finset G) (h1 : 1 ∈ S) : ∃ P, Signs S P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : ∃ x ∈ S, x ≠ 1
    · obtain ⟨w,hne,prod,conj⟩ := weights sep S hs
      have w1 : w 1 = 0 := by
        have h := prod 1 h1 1 h1 (by simpa)
        rw [mul_one] at h
        omega
      let T := S.filter (fun x => w x = 0)
      have mem (x : G) (hx : x ∈ S) (hw : w x = 0) : x ∈ T :=
        Finset.mem_filter.mpr ⟨hx,hw⟩
      obtain ⟨Q,hQ⟩ := ih T (Finset.filter_ssubset.mpr hne) (mem 1 h1 w1)
      refine ⟨fun x => 0 < w x ∨ w x = 0 ∧ Q x,?_⟩
      constructor
      · simp [w1,hQ.one]
      · intro x hx hi hn
        have h := prod x hx x⁻¹ hi (by simpa)
        rw [mul_inv_cancel,w1] at h
        rcases lt_trichotomy (w x) 0 with hl|hz|hr
        · have hp : 0 < w x⁻¹ := by omega
          simp [hl.not_gt,hl.ne,hp]
        · have hi' : w x⁻¹ = 0 := by omega
          simpa [hz,hi'] using hQ.inv x (mem x hx hz) (mem _ hi hi') hn
        · have hm : w x⁻¹ < 0 := by omega
          simp [hr,hm.not_gt,hm.ne]
      · intro x hx y hy hxy hp hq
        have h := prod x hx y hy hxy
        rcases hp with hp|⟨hp,hp'⟩ <;> rcases hq with hq|⟨hq,hq'⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · have hz : w (x*y) = 0 := by omega
          exact Or.inr ⟨hz,hQ.mul x (mem _ hx hp) y (mem _ hy hq) (mem _ hxy hz) hp' hq'⟩
      · intro x hx y hy hc hp
        have h := conj x hx y hy hc
        rcases hp with hp|⟨hp,hp'⟩
        · exact Or.inl (h ▸ hp)
        · have hz := h.symm.trans hp
          exact Or.inr ⟨hz,hQ.conj x (mem _ hx hp) y (mem _ hy hz) hc hp'⟩
    · exact ⟨fun _ => False,not_false,fun x hx _ hn => (hs ⟨x,hx,hn⟩).elim,
        fun _ _ _ _ _ h => h.elim,fun _ _ _ _ _ h => h.elim⟩

theorem cone (sep : ∀ q : ℕ, q.Prime → ResiduallyP q G) :
    ∃ P : G → Prop, ¬P 1 ∧ (∀ x, x ≠ 1 → (P x ↔ ¬P x⁻¹)) ∧
      (∀ x y, P x → P y → P (x*y)) ∧ ∀ x y, IsConj x y → P x → P y := by
  choose F hf using fun S : Finset G => finite_signs sep (insert 1 S) (Finset.mem_insert_self _ _)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter (Finset G))
  have mem (x : G) : ∀ᶠ S in (u : Filter (Finset G)), x ∈ insert (1 : G) S :=
    ((eventually_ge_atTop ({x} : Finset G)).filter_mono hu).mono fun _ h =>
      Finset.mem_insert_of_mem (h (Finset.mem_singleton_self _))
  let P (x : G) := ∀ᶠ S in (u : Filter (Finset G)), F S x
  refine ⟨P,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨S,hs⟩ := h.exists
    exact (hf S).one hs
  · intro x hn
    have h : ∀ᶠ S in (u : Filter (Finset G)), F S x ↔ ¬F S x⁻¹ :=
      ((mem x).and (mem x⁻¹)).mono fun S hs => (hf S).inv x hs.1 hs.2 hn
    exact ⟨fun hp => Ultrafilter.eventually_not.mp (hp.congr h),
      fun hp => (Ultrafilter.eventually_not.mpr hp).congr (h.mono fun _ e => e.symm)⟩
  · intro x y hx hy
    exact (((mem x).and ((mem y).and (mem (x*y)))).and (hx.and hy)).mono fun S h =>
      (hf S).mul x h.1.1 y h.1.2.1 h.1.2.2 h.2.1 h.2.2
  · intro x y he hx
    exact ((mem x).and ((mem y).and hx)).mono fun S h =>
      (hf S).conj x h.1 y h.2.1 he h.2.2

theorem biorder (sep : ∀ q : ℕ, q.Prime → ResiduallyP q G) :
    ∃ _ : LinearOrder G, MulLeftMono G ∧ MulRightMono G := by
  obtain ⟨P,h1,hi,hm,hc⟩ := cone sep
  let r (a b : G) := P (a⁻¹*b)
  have : IsStrictTotalOrder G r := {
    irrefl a := by simpa [r] using h1
    trans a b c h k := by simpa [mul_assoc,r] using hm _ _ h k
    trichotomous a b h k := by
      by_contra hn
      exact h ((hi _ (mt inv_mul_eq_one.mp hn)).mpr (by simpa [r] using k))
  }
  let L := linearOrderOfSTO r
  refine ⟨L,⟨?_⟩,⟨?_⟩⟩
  · intro a b c h
    rcases h.eq_or_lt with he|hl
    · rw [he]
    · apply le_of_lt
      change P ((a*b)⁻¹ * (a*c))
      change P (b⁻¹*c) at hl
      simpa [mul_assoc] using hl
  · intro a b c h
    rcases h.eq_or_lt with he|hl
    · rw [he]
    · apply le_of_lt
      exact hc (b⁻¹*c) ((b*a)⁻¹ * (c*a)) (isConj_iff.mpr
        ⟨a⁻¹,by simp [mul_assoc]⟩) hl

end TwoLink.Algebra.ResidualOrder
