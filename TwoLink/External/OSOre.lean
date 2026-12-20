module

public import TwoLink.External.OSGrading
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Right fractions of a crossed product

A finite family supported in fewer degrees than its cardinality satisfies
a nontrivial right linear relation over the identity component. For a finite
quotient this proves closure under inversion. For a commutative quotient,
a finite set with small expansion gives common right multiples.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical Pointwise
open Function

namespace Growth

variable {Q : Type} [CommGroup Q]

def box (S : Finset Q) (n : ℕ) : Finset Q :=
  Finset.univ.image fun a : S → Fin (n+1) => ∏ i : S, i.val ^ (a i).val

lemma box_mem (S : Finset Q) (T : Subgroup Q) (hs : ∀ q ∈ S, q ∈ T)
    (n : ℕ) : ∀ q ∈ box S n, q ∈ T := by
  intro q h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact T.prod_mem fun i _ => T.pow_mem (hs _ i.property) _

lemma shift (S : Finset Q) (n : ℕ) : S * box S n ⊆ box S (n+1) := by
  intro x hx
  obtain ⟨s,hs,q,hq,rfl⟩ := Finset.mem_mul.mp hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
  let v : S := ⟨s,hs⟩
  let b (i : S) : Fin (n+2) := ⟨(if i = v then 1 else 0) + (a i).val,by split <;> omega⟩
  refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
  have he (i : S) : i.val ^ (if i = v then (1 : ℕ) else 0) = if i = v then i.val else 1 := by
    split <;> simp
  simp only [b,pow_add,Finset.prod_mul_distrib,he]
  rw [Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]

lemma growth (k : ℕ) : ∃ n : ℕ, (n+1)^k < 2^n := by
  let m := 2*(k+1)
  refine ⟨2^m,?_⟩
  have lt : (m+1)*k < 2^m := by
    have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
    have he := Nat.mul_le_mul h h
    unfold m
    rw [Nat.mul_comm 2 (k+1),pow_mul,pow_two,pow_succ]
    nlinarith
  have he : 2^m+1 ≤ 2^(m+1) := by rw [pow_succ]; have : 1 ≤ 2^m := Nat.one_le_two_pow; omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_left he k)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) lt

theorem small (S : Finset Q) (T : Subgroup Q) (hs : ∀ q ∈ S, q ∈ T) :
    ∃ W : Finset Q, (∀ q ∈ W, q ∈ T) ∧ (S * W).card < 2 * W.card := by
  by_contra! h
  have bound (n : ℕ) : 2^n ≤ (box S n).card := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ => 0))⟩
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ ih).trans
        ((h _ (box_mem S T hs n)).trans (Finset.card_le_card (shift S n)))
  obtain ⟨n,hn⟩ := growth S.card
  have ht : (box S n).card ≤ (n+1)^S.card := by
    unfold box
    apply Finset.card_image_le.trans
    simp
  exact hn.not_ge ((bound n).trans ht)

end Growth

lemma right_dependence {F I J : Type} [DivisionRing F] [Fintype I] [Fintype J]
    (a : I → J → F) (h : Fintype.card J < Fintype.card I) :
    ∃ v : I → F, v ≠ 0 ∧ ∀ j, ∑ i, a i j * v i = 0 := by
  let M := Matrix.of fun i j => MulOpposite.op (a i j)
  have hn : ¬Injective (Matrix.toLinearMapRight' M) := by
    intro hi
    have hf := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_pi] at hf
    exact h.not_ge hf
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨w,hw,hnz⟩ := hn
  refine ⟨fun i => MulOpposite.unop (w i),fun e => hnz (funext fun i =>
    MulOpposite.unop_injective (congrFun e i)),fun j => ?_⟩
  have he := congrArg MulOpposite.unop (congrFun hw j)
  simpa [Matrix.toLinearMapRight'_apply,Matrix.vecMul,dotProduct,M] using he


namespace Crossed

variable {p : ℕ} {G Q D : Type} [Group G] [Group Q] [DivisionRing D]
  {U : Subgroup G} {r : Realization p G D} {π : U →* Q}

abbrev Base (r : Realization p G D) (π : U →* Q) := ↥(r.divClosure (kernel π))

/-- A system with too many rows has a nontrivial right relation,
even when the coefficient division ring is noncommutative. -/
lemma relation {I : Type} [Fintype I] {S : Finset Q} (hS : ∀ q ∈ S, q ∈ π.range)
    (a : I → crossed r π) (ha : ∀ i, (coeff (a i)).support ⊆ S)
    (lt : S.card < Fintype.card I) :
    ∃ v : I → Base r π, v ≠ 0 ∧ ∑ i, eval r π (a i) * (v i : D) = 0 := by
  choose g hg using fun q : S => show ∃ u : U, π u = q.val from hS _ q.property
  have mem (i : I) (q : S) : r.ρ (g q : G)⁻¹ * coeff (a i) q.val ∈ r.divClosure (kernel π) := by
    apply Piece.one_iff.mp
    have h := ((Piece.atom r π (g q)).inv).mul (piece (a i) q.val)
    rw [hg,inv_mul_cancel] at h
    rwa [map_inv]
  let M (i : I) (q : S) : Base r π := ⟨_,mem i q⟩
  obtain ⟨v,hv,he⟩ := right_dependence M (by simpa using lt)
  refine ⟨v,hv,?_⟩
  have eq (i : I) : eval r π (a i) = ∑ q : S, coeff (a i) q.val := by
    rw [eval_sum,← Finset.sum_subtype S (fun _ => Iff.rfl)]
    exact Finset.sum_subset (ha i) fun j _ h => Finsupp.notMem_support_iff.mp h
  simp only [eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hz := congrArg (r.divClosure (kernel π)).subtype (he q)
  rw [map_sum,map_zero] at hz
  simp only [map_mul] at hz
  have hz' := congrArg (fun d => r.ρ (g q) * d) hz
  simp only [Finset.mul_sum,mul_zero,Subfield.subtype_apply,M,← mul_assoc,
    ← map_mul,mul_inv_cancel,map_one,one_mul] at hz'
  exact hz'

def term (r : Realization p G D) (π : U →* Q) (g : U) : crossed r π :=
  single _ _ (Piece.atom r π g)

@[simp] lemma eval_term (g : U) : eval r π (term r π g) = r.ρ g :=
  eval_single _ _ _

def constant (x : Base r π) : crossed r π :=
  single 1 x.val (Piece.one_iff.mpr x.property)

@[simp] lemma eval_constant (x : Base r π) : eval r π (constant x) = x.val :=
  eval_single _ _ _

def combine {S : Finset Q} (g : S → U) (v : S → Base r π) : crossed r π :=
  ∑ q : S, term r π (g q) * constant (v q)

lemma eval_combine {S : Finset Q} (g : S → U) (v : S → Base r π) :
    eval r π (combine g v) = ∑ q : S, r.ρ (g q) * (v q : D) := by
  simp [combine]

lemma combine_injective (hl : r.Linnell) {S : Finset Q} (g : S → U)
    (hg : ∀ q, π (g q) = q.val) (v : S → Base r π)
    (h : eval r π (combine g v) = 0) : v = 0 := by
  have he : combine g v = 0 := eval_injective hl (h.trans (map_zero _).symm)
  have hc (k q : S) : coeff (term r π (g k) * constant (v k)) q.val =
      if q = k then r.ρ (g k) * (v k : D) else 0 := by
    change (((MonoidAlgebra.single (π (g k)) (r.ρ (g k))) *
      MonoidAlgebra.single (1 : Q) (v k : D)).coeff q.val) = _
    simp only [MonoidAlgebra.single_mul_single,mul_one,hg,MonoidAlgebra.coeff_single,
      Finsupp.single_apply,Subtype.val_inj]
  funext q
  have eq := congrArg (fun x => coeff x q.val) he
  change coeff (combine g v) q.val = 0 at eq
  have hs : coeff (combine g v) q.val =
      ∑ k : S, coeff (term r π (g k) * constant (v k)) q.val := by
    unfold combine
    change ((crossed r π).subtype (∑ k : S, term r π (g k) * constant (v k))).coeff q.val = _
    rw [map_sum,MonoidAlgebra.coeff_sum,sum_apply]
    rfl
  simp only [hs,hc,Fintype.sum_ite_eq] at eq
  exact Subtype.ext ((mul_eq_zero.mp eq).resolve_left (rho_ne r _))


lemma supp (x : crossed r π) : ∀ q ∈ (coeff x).support, q ∈ π.range :=
  fun _ h => (piece x _).nonzero (Finsupp.mem_support_iff.mp h)

lemma eval_ne (hl : r.Linnell) {x : crossed r π} (h : x ≠ 0) : eval r π x ≠ 0 :=
  fun e => h (eval_injective hl (e.trans (map_zero _).symm))

/-- Finite quotient case. A linear relation between 1 and the right
translates of x must have nonzero coefficient at 1. -/
lemma finite_inverse [Finite Q] (hl : r.Linnell) (x : crossed r π) :
    ∃ y : crossed r π, eval r π y = (eval r π x)⁻¹ := by
  by_cases hz : eval r π x = 0
  · exact ⟨0,by rw [hz,inv_zero,map_zero]⟩
  let S := (Set.toFinite (π.range : Set Q)).toFinset
  have hS : ∀ q, q ∈ S ↔ q ∈ π.range := fun _ => Set.Finite.mem_toFinset _
  choose g hg using fun q : S => show ∃ u : U, π u = q.val from (hS _).mp q.property
  let a : Option S → crossed r π
    | none => 1
    | some q => x * term r π (g q)
  obtain ⟨v,hv,eq⟩ := relation (S := S) (fun q => (hS _).mp) a
    (fun i q h => (hS _).mpr (supp _ q h)) (by simp)
  let w := fun q => v (some q)
  let y := combine g w
  have he : (v none : D) + eval r π x * eval r π y = 0 := by
    rw [Fintype.sum_option] at eq
    simp only [a,map_one,one_mul,map_mul,eval_term,mul_assoc] at eq
    simpa only [y,w,eval_combine,Finset.mul_sum] using eq
  have hn : (v none : D) ≠ 0 := by
    intro h
    rw [h,zero_add] at he
    have zero := combine_injective hl g hg w ((mul_eq_zero.mp he).resolve_left hz)
    apply hv
    funext q
    cases q with
    | none => exact Subtype.ext h
    | some i => exact congrFun zero i
  refine ⟨-(y * constant ((v none)⁻¹)),?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [map_neg,map_mul,eval_constant,mul_neg,← mul_assoc,eq_neg_of_add_eq_zero_right he,
    neg_mul,neg_neg]
  exact mul_inv_cancel₀ hn

theorem finite_decomposition [Finite Q] (hl : r.Linnell) (π : U →* Q) {d : D}
    (h : d ∈ r.divClosure U) : ∃ y : crossed r π, eval r π y = d := by
  unfold Realization.divClosure at h
  induction h using Subfield.closure_induction with
  | mem a ha =>
    rcases ha with ⟨c,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨constant ⟨_,scalar_mem r _ c⟩,eval_constant _⟩
    · exact ⟨term _ _ ⟨g,hg⟩,eval_term _⟩
  | one => exact ⟨1,map_one _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩
  | neg _ _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨-x,map_neg _ _⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x*y,map_mul _ _ _⟩
  | inv _ _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact finite_inverse hl x

lemma shift_support {S W : Finset Q} (x : crossed r π) (hx : (coeff x).support ⊆ S)
    (g : U) (hg : π g ∈ W) :
    (coeff (x * term r π g)).support ⊆ S * W := by
  intro q h
  have hn := Finsupp.mem_support_iff.mp h
  change (x.val * MonoidAlgebra.single (π g) (r.ρ g)).coeff q ≠ 0 at hn
  rw [MonoidAlgebra.coeff_mul_single_apply] at hn
  exact Finset.mem_mul.mpr ⟨q*(π g)⁻¹,hx (Finsupp.mem_support_iff.mpr
    (left_ne_zero_of_mul hn)),π g,hg,inv_mul_cancel_right _ _⟩

section Commutative

variable {Q : Type} [CommGroup Q] {π : U →* Q}

/-- Right Ore condition for the crossed product over an abelian quotient. -/
theorem ore (hl : r.Linnell) (x y : crossed r π) (hy : y ≠ 0) :
    ∃ u v : crossed r π, u ≠ 0 ∧ x*u = y*v := by
  let S := (coeff x).support ∪ (coeff y).support
  have hS : ∀ q ∈ S, q ∈ π.range := fun q h =>
    (Finset.mem_union.mp h).elim (supp x q) (supp y q)
  obtain ⟨W,hW,hw⟩ := Growth.small S π.range hS
  choose g hg using fun q : W => show ∃ u : U, π u = q.val from hW _ q.property
  let a (i : Bool × W) := (if i.1 then x else y) * term r π (g i.2)
  have sub (i : Bool × W) : (coeff (a i)).support ⊆ S * W := by
    refine shift_support _ ?_ _ (by rw [hg]; exact i.2.property)
    split
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hs : ∀ q ∈ S * W, q ∈ π.range := by
    intro q h
    obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_mul.mp h
    exact π.range.mul_mem (hS _ hv) (hW _ hw)
  obtain ⟨v,hv,he⟩ := relation hs a sub (by simpa using hw)
  let u (b : Bool) := combine g (fun q => v (b,q))
  have heq : eval r π x * eval r π (u true) + eval r π y * eval r π (u false) = 0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at he
    simpa only [a,u,ite_true,Bool.false_eq_true,ite_false,map_mul,eval_term,mul_assoc,
      eval_combine,Finset.mul_sum] using he
  refine ⟨u true,-u false,?_,eval_injective hl ?_⟩
  · intro h
    have hu : eval r π (u true) = 0 := by rw [h,map_zero]
    rw [hu,mul_zero,zero_add] at heq
    have hv' := (mul_eq_zero.mp heq).resolve_left (eval_ne hl hy)
    apply hv
    funext i
    rcases i with ⟨_|_,i⟩
    · exact congrFun (combine_injective hl g hg _ hv') i
    · exact congrFun (combine_injective hl g hg _ hu) i
  rw [map_mul,map_mul,map_neg,mul_neg]
  exact eq_neg_of_add_eq_zero_left heq


/-- Every element of the division closure has a finite right fraction. -/
theorem clear (hl : r.Linnell) (π : U →* Q) {d : D} (h : d ∈ r.divClosure U) :
    ∃ x y : crossed r π, y ≠ 0 ∧ d * eval r π y = eval r π x := by
  unfold Realization.divClosure at h
  induction h using Subfield.closure_induction with
  | mem a ha =>
    rcases ha with ⟨c,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨constant ⟨_,scalar_mem r _ c⟩,1,one_ne_zero,by rw [map_one,mul_one,eval_constant]⟩
    · exact ⟨term _ _ ⟨g,hg⟩,1,one_ne_zero,by rw [map_one,mul_one,eval_term]⟩
  | one => exact ⟨1,1,one_ne_zero,by rw [one_mul]⟩
  | neg a _ ha =>
    obtain ⟨x,y,hy,he⟩ := ha
    exact ⟨-x,y,hy,by rw [neg_mul,he,map_neg]⟩
  | inv a _ ha =>
    obtain ⟨x,y,hy,he⟩ := ha
    by_cases h : a = 0
    · exact ⟨0,1,one_ne_zero,by rw [h,inv_zero,zero_mul,map_zero]⟩
    have hx : x ≠ 0 := fun e => mul_ne_zero h (eval_ne hl hy)
      (by rw [he,e,map_zero])
    exact ⟨y,x,hx,by rw [← he,inv_mul_cancel_left₀ h]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,y,hy,he⟩ := ha
    obtain ⟨s,t,ht,hk⟩ := hb
    obtain ⟨u,v,hu,huv⟩ := ore hl y t ht
    have nz : y*u ≠ 0 := fun h => mul_ne_zero (eval_ne hl hy) (eval_ne hl hu)
      (by rw [← map_mul,h,map_zero])
    refine ⟨x*u+s*v,y*u,nz,?_⟩
    rw [add_mul,huv,show b * eval r π (t*v) = eval r π (s*v) by rw [map_mul,← mul_assoc,hk,map_mul],
      ← huv,map_mul,← mul_assoc,he,map_add,map_mul,map_mul]
  | mul a b _ _ ha hb =>
    obtain ⟨x,y,hy,he⟩ := ha
    obtain ⟨s,t,ht,hk⟩ := hb
    obtain ⟨u,v,hu,huv⟩ := ore hl s y hy
    have nz : t*u ≠ 0 := fun h => mul_ne_zero (eval_ne hl ht) (eval_ne hl hu)
      (by rw [← map_mul,h,map_zero])
    refine ⟨x*v,t*u,nz,?_⟩
    rw [map_mul,mul_assoc,← mul_assoc b,hk,← map_mul,huv,map_mul,← mul_assoc,he,map_mul]

end Commutative
end Crossed
end TwoLink.Algebra.Published.OS
