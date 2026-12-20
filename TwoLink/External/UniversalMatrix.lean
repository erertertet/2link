module

public import TwoLink.ParafreeProof.Inputs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Lifting augmentation along a tower of p-power index

A nonzero kernel in the regular representation would have a nonzero
fixed vector, since it is a finite vector space over the prime field.
On fixed vectors an augmented Fox matrix acts by the identity.

We record each edge's change of height in a Laurent polynomial matrix.
Specializing at 1 gives the regular action, so the determinant is nonzero.
A singular matrix over the Linnell ring would supply a left null vector
with one entry equal to 1. Expand its entries using Okun–Schreve. Pairing
these rows with the adjugate forces every coefficient of the determinant
to vanish.

This proves the augmentation case needed in the Frattini tower.
The ring used in the slicing theorem is built in `UniversalSeries`.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Published

open Matrix Fox
open scoped Classical

variable {p : ℕ} {G I Q D : Type} [Group G] [Group Q] [DivisionRing D]

/-- Singularity over a division ring gives a left null vector normalized
at one chosen nonzero component. No determinant over D is needed. -/
lemma normalized_kernel [Fintype I] [DecidableEq I] (M : Matrix I I D) (h : ¬ IsUnit M) :
    ∃ (b : I → D) (i : I), b i = 1 ∧ b ᵥ* M = 0 := by
  have fail : ¬ Function.Injective (toLinearMapRight' M) := by
    intro hi
    let e := LinearEquiv.ofBijective (toLinearMapRight' M)
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    let B := (toLinearMapRight' (R := D) (m := I) (n := I)).symm e.symm.toLinearMap
    have right : M * B = 1 := by
      apply toLinearMapRight'.injective
      rw [toLinearMapRight'_mul,toLinearMapRight'_one]
      simp only [B,LinearEquiv.apply_symm_apply]
      exact LinearMap.ext (fun x => e.symm_apply_apply x)
    have left : B * M = 1 := by
      apply toLinearMapRight'.injective
      rw [toLinearMapRight'_mul,toLinearMapRight'_one]
      simp only [B,LinearEquiv.apply_symm_apply]
      exact LinearMap.ext (fun x => e.apply_symm_apply x)
    exact h ⟨⟨M,B,right,left⟩,rfl⟩
  rw [← LinearMap.ker_eq_bot] at fail
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fail
  have ex : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := ex
  exact ⟨(u i)⁻¹ • u,i,inv_mul_cancel₀ hi,by
    rw [smul_vecMul,show u ᵥ* M = 0 from hu,smul_zero]⟩

namespace Augmentation

variable [Fact p.Prime] [Fintype I] [Fintype Q]

/-- The regular action commutes with left translation. This version is
stated for any scalar matrix with the indicated action on a column. -/
theorem regular [DecidableEq I] [DecidableEq Q]
    (hQ : IsPGroup p Q) {A : Block p G I} (ha : Augmented A) (q : G →* Q)
    (M : Matrix (I × Q) (I × Q) (ZMod p))
    (hM : ∀ x i a, (M *ᵥ x) (i,a) = pair (A i) (fun e => x (e.2,a*q e.1))) :
    IsUnit M := by
  let K := LinearMap.ker M.mulVecLin
  let move (c : Q) (x : K) : K := ⟨fun v => x.val (v.1,c⁻¹*v.2),by
    apply LinearMap.mem_ker.mpr
    funext v
    rcases v with ⟨i,a⟩
    have hx : M *ᵥ x.val = 0 := x.property
    have h := congrFun hx (i,c⁻¹*a)
    rw [hM] at h
    rw [mulVecLin_apply,hM]
    simpa only [mul_assoc,Pi.zero_apply] using h⟩
  let action : MulAction Q K := {
    smul := move
    one_smul x := by
      apply Subtype.ext
      funext v
      change x.val (v.1,(1:Q)⁻¹*v.2) = _
      simp
    mul_smul a b x := by
      apply Subtype.ext
      funext v
      change x.val (v.1,(a*b)⁻¹*v.2) = x.val (v.1,b⁻¹*(a⁻¹*v.2))
      rw [_root_.mul_inv_rev,mul_assoc]
  }
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot]
  by_contra hn
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have : Nontrivial K := ⟨⟨u,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩
  let _ := Fintype.ofFinite K
  have hd : p ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := K)).ne'
  have hz : (0 : K) ∈ MulAction.fixedPoints Q K :=
    MulAction.mem_fixedPoints.mpr fun _ => rfl
  obtain ⟨f,hf,hf0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd hz
  have const (a c : Q) (i : I) : f.val (i,a*c) = f.val (i,a) := by
    have e := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hf (a*c*a⁻¹)⁻¹)
    have he : f.val (i,((a*c*a⁻¹)⁻¹)⁻¹*a) = f.val (i,a) := congrFun e (i,a)
    simpa using he
  apply hf0
  apply Subtype.ext
  funext v
  rcases v with ⟨i,a⟩
  have hk : M *ᵥ f.val = 0 := f.property
  have e := congrFun hk (i,a)
  rw [hM] at e
  simp only [const] at e
  exact e.symm.trans (ha i (fun j => f.val (j,a)))

/-- The exponent group of Laurent monomials, written multiplicatively. -/
abbrev Height := Multiplicative ℤ
abbrev Laurent (p : ℕ) := MonoidAlgebra (ZMod p) Height

variable {H : Subgroup G} [H.Normal] [Fintype (G ⧸ H)]
  {ξ : H →* Height} {r : Realization p G D}

def aug (p : ℕ) [Fact p.Prime] : Laurent p →+* ZMod p :=
  (MonoidAlgebra.lift _ _ _ 1).toRingHom

@[simp] lemma aug_single (a : Height) (c : ZMod p) :
    aug p (MonoidAlgebra.single a c) = c := by
  simp [aug,MonoidAlgebra.lift_single]

def target (a : G ⧸ H) (e : G × I) : I × (G ⧸ H) :=
  (e.2,a * QuotientGroup.mk' H e.1)

variable [DecidableEq I] [DecidableEq (G ⧸ H)]

/-- Record the jump of each edge as a Laurent monomial. -/
def weighted (ξ : H →* Height) (s : Section H) (A : Block p G I) :
    Matrix (I × (G ⧸ H)) (I × (G ⧸ H)) (Laurent p) :=
  Matrix.of fun u v => ∑ e ∈ (A u.1).support,
    if target u.2 e = v then MonoidAlgebra.single (ξ (s.jump u.2 e.1)) (A u.1 e) else 0

lemma weighted_aug (ξ : H →* Height) (s : Section H) (A : Block p G I)
    (x : I × (G ⧸ H) → ZMod p) (i : I) (a : G ⧸ H) :
    ((aug p).mapMatrix (weighted ξ s A) *ᵥ x) (i,a) =
      pair (A i) (fun e => x (target a e)) := by
  simp only [mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,weighted,
    Matrix.of_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [apply_ite (aug p),map_zero,aug_single,ite_mul,zero_mul,Fintype.sum_ite_eq]

theorem det_ne_zero (hQ : IsPGroup p (G ⧸ H)) (ξ : H →* Height) (s : Section H)
    {A : Block p G I} (ha : Augmented A) :
    (weighted ξ s A).det ≠ 0 := by
  have hu := regular hQ ha (QuotientGroup.mk' H) _ (weighted_aug ξ s A)
  have he := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← RingHom.map_det] at he
  exact fun e => he (by rw [e,map_zero])

variable (E : Expansion r ξ)

open Gradient

omit [H.Normal] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] in
/-- To probe a coefficient after multiplying by a Laurent polynomial,
only a finite union of height levels is needed. -/
lemma test_finite (b : E.L) (f : Laurent p) (t : Height) :
    Function.HasFiniteSupport
      (fun h : H => E.valAt h b * f.coeff ((ξ h)⁻¹ * t)) := by
  apply (f.coeff.support.finite_toSet.biUnion (fun a _ =>
    E.finite b (t.toAdd - a.toAdd))).subset
  intro h he
  have hn : E.valAt h b * f.coeff ((ξ h)⁻¹ * t) ≠ 0 := he
  refine Set.mem_biUnion (x := (ξ h)⁻¹ * t)
    (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hn))
    ⟨left_ne_zero_of_mul hn,?_⟩
  simp only [ht,toAdd_mul,toAdd_inv]
  omega

/-- Pair an element of the expansion subring with a finite Laurent
polynomial. The result is the coefficient at the specified height. -/
def test (t : Height) : E.L →+ Laurent p →+ ZMod p where
  toFun b := {
    toFun f := ∑ᶠ h : H, E.valAt h b * f.coeff ((ξ h)⁻¹ * t)
    map_zero' := by simp
    map_add' f g := by
      simp only [MonoidAlgebra.coeff_add,add_apply,mul_add]
      exact finsum_add_distrib (test_finite E b f t) (test_finite E b g t)
  }
  map_zero' := by ext; simp
  map_add' b c := by
    apply AddMonoidHom.ext
    intro f
    change (∑ᶠ h : H, E.valAt h (b+c) * f.coeff ((ξ h)⁻¹ * t)) = _
    simp only [map_add,add_mul]
    exact finsum_add_distrib (test_finite E b f t) (test_finite E c f t)

omit [H.Normal] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] in
lemma test_one (t : Height) (f : Laurent p) : test E t 1 f = f.coeff t := by
  change (∑ᶠ h : H, E.valAt h 1 * f.coeff ((ξ h)⁻¹ * t)) = _
  rw [finsum_eq_single _ 1 (fun h hh => by simp [E.unit,hh])]
  simp [E.unit]

omit [H.Normal] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] in
lemma test_shift (t : Height) (f : Laurent p) (b : E.L) (h : H) (c : ZMod p) :
    test E t b (MonoidAlgebra.single (ξ h) c * f) = test E t (b * E.atom c h) f := by
  change (∑ᶠ a : H, E.valAt a b * (MonoidAlgebra.single (ξ h) c * f).coeff ((ξ a)⁻¹ * t)) =
    ∑ᶠ a : H, E.valAt a (b * E.atom c h) * f.coeff ((ξ a)⁻¹ * t)
  conv_rhs => rw [← finsum_comp_equiv (Equiv.mulRight h)]
  apply finsum_congr
  intro a
  simp only [MonoidAlgebra.coeff_single_mul_apply,Equiv.coe_mulRight,Expansion.atom,E.shift,
    mul_inv_cancel,mul_one,map_mul,_root_.mul_inv_rev,mul_assoc]

omit [Fintype I] in
lemma test_entry (t : Height) (s : Section H) (u : E.Row)
    (e : G × I) (c : ZMod p) (v : I × (G ⧸ H)) (r₀ : Laurent p) :
    (∑ a : G ⧸ H, test E t (u a)
      ((if target a e = v then MonoidAlgebra.single (ξ (s.jump a e.1)) c else 0) * r₀)) =
      test E t ((if e.2 = v.1 then E.move s u c e.1 else 0 : E.Row) v.2) r₀ := by
  rcases v with ⟨j,z⟩
  rw [Finset.sum_eq_single (z * (QuotientGroup.mk' H e.1)⁻¹)]
  · by_cases he : e.2 = j
    · simp only [target,inv_mul_cancel_right,he,ite_true,
        test_shift,Expansion.move]
    · simp [target,he]
  · intro a _ hn
    have hne : a * QuotientGroup.mk' H e.1 ≠ z := fun h => hn (eq_mul_inv_iff_mul_eq.mpr h)
    simp only [target,Prod.mk.injEq,hne,and_false,ite_false,zero_mul,map_zero]
  · simp

lemma test_column (t : Height) (s : Section H) (f : I → E.Row) (A : Block p G I)
    (v : I × (G ⧸ H)) (r₀ : Laurent p) :
    (∑ u : I × (G ⧸ H), test E t (f u.1 u.2) (weighted ξ s A u v * r₀)) =
      test E t (E.column s f A v.1 v.2) r₀ := by
  have eval_sum {J : Type} (S : Finset J) (g : J → Laurent p →+ ZMod p) :
      (∑ j ∈ S, g j) r₀ = ∑ j ∈ S, g j r₀ :=
    map_sum (AddMonoidHom.eval r₀) g S
  simp only [Fintype.sum_prod_type,weighted,Matrix.of_apply,Finset.sum_mul,map_sum,
    Expansion.column,Finset.sum_apply,eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => test_entry E t s (f i) e (A i e) v r₀)

/-- Pair a null row with the adjugate, retaining the coefficient at height `t`. -/
lemma determinant_test (s : Section H) (f : I → E.Row) (A : Block p G I)
    (hf : ∀ j, E.column s f A j = 0) (u : I × (G ⧸ H)) (t : Height) :
    test E t (f u.1 u.2) (weighted ξ s A).det = 0 := by
  let M := weighted ξ s A
  have he (v : I × (G ⧸ H)) :
      (∑ a : I × (G ⧸ H), test E t (f a.1 a.2) (M a v * M.adjugate v u)) = 0 := by
    rw [test_column E t s f A v (M.adjugate v u),hf]
    simp
  have h : (∑ a : I × (G ⧸ H), test E t (f a.1 a.2) ((M * M.adjugate) a u)) = 0 := by
    simp only [Matrix.mul_apply,map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ => he v
  rw [Matrix.mul_adjugate,Finset.sum_eq_single u] at h
  · simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using h
  · intro a _ han
    simp [han]
  · simp

/-- For a tower of p-power index, the required invertibility follows
from a simultaneous expansion of just the entries of a hypothetical
kernel vector. Full comparison with arbitrary division rings is unnecessary. -/
theorem invertible [Group.FG G] (os : OkunSchreve)
    (C : RFRS G) (index : ∀ n, ∃ k : ℕ, (C.H n).index = p^k)
    (r : Realization p G D) (hl : r.Linnell) {A : Block p G I}
    (ha : Augmented A) : IsUnit (r.matrix A) := by
  by_contra h
  obtain ⟨b,i,hi,hb⟩ := normalized_kernel (r.matrix A) h
  obtain ⟨n,χ,hexp⟩ := os G C p D r hl I b
  obtain ⟨k,hk⟩ := index n
  let _ := Fintype.ofFinite (G ⧸ C.H n)
  have hQ : IsPGroup p (G ⧸ C.H n) := IsPGroup.of_card (n := k) hk
  choose rep hr using QuotientGroup.mk'_surjective (C.H n)
  let s : Section (C.H n) := ⟨rep,hr⟩
  obtain ⟨P,hP⟩ := (hexp s).1
  choose f hf using hP (1 : G ⧸ C.H n)
  have hcol (j : I) : P.column s f A j = 0 := by
    apply P.evaluate_injective s hl
    rw [P.evaluate_column,map_zero]
    simp only [hf,mul_assoc,← Finset.mul_sum]
    rw [show (∑ l, b l * r.matrix A l j) = 0 from congrFun hb j,mul_zero]
  have pivot : f i 1 = 1 := by
    have he : f i = P.basis s (s.rep 1) := by
      apply P.evaluate_injective s hl
      rw [hf,hi,mul_one,P.evaluate_basis]
    rw [he]
    simp only [Expansion.basis,s.right,ite_true,Section.part_rep]
    apply Subtype.ext
    simp
  apply det_ne_zero hQ χ s ha
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  have hc := determinant_test P s f A hcol (i,1) t
  dsimp only at hc
  rw [pivot,test_one] at hc
  exact hc

end Augmentation

/-- Version of `restriction` for towers of p-power index. -/
theorem restriction_of_linnell [Fact p.Prime] [Group.FG G] [Finite I]
    (r : Realization p G D) (hl : r.Linnell) (os : OkunSchreve)
    (C : RFRS G) (index : ∀ n, ∃ k : ℕ, (C.H n).index = p^k)
    {A : Block p G I} (h : Augmented A) :
    ∃ (n : ℕ) (ξ : C.H n →* Multiplicative ℤ),
      ∀ s : Section (C.H n), InverseRows A s ξ ∧ InverseRows A s ξ⁻¹ := by
  classical
  let _ := Fintype.ofFinite I
  exact matrix_restriction os G C p D r hl I A
    (Augmentation.invertible os C index r hl h)

end TwoLink.Algebra.Published
