module

public import TwoLink.External.OSTower
public import Mathlib.Algebra.Order.Monoid.Lex

/-!
# Iterated expansions for lexicographic products

The expansion in a lexicographic product is obtained by expanding
the outer coefficients in the inner order. The proof uses one finite
right denominator common to the product grading. There is no need to
interchange infinite sums.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries Crossed

variable {p : ℕ} {G Q P D : Type} [Group G] [CommGroup Q] [CommGroup P]
  [LinearOrder Q] [LinearOrder P] [MulLeftMono Q] [MulRightMono Q]
  [MulLeftMono P] [MulRightMono P] [DivisionRing D] {U : Subgroup G}
  {r : Realization p G D} {d a : D}

omit [MulRightMono Q] [MulRightMono P] in
scoped instance lexLeft : MulLeftMono (Q ×ₗ P) where
  elim a b c h := by
    apply Prod.Lex.le_iff.mpr
    rcases Prod.Lex.le_iff.mp h with h|⟨h,k⟩
    · exact Or.inl (mul_lt_mul_right h (ofLex a).1)
    exact Or.inr ⟨congrArg ((ofLex a).1 * ·) h,mul_le_mul_right k (ofLex a).2⟩

omit [MulLeftMono Q] [MulLeftMono P] in
scoped instance lexRight : MulRightMono (Q ×ₗ P) where
  elim a b c h := by
    apply Prod.Lex.le_iff.mpr
    rcases Prod.Lex.le_iff.mp h with h|⟨h,k⟩
    · exact Or.inl (mul_lt_mul_left h (ofLex a).1)
    exact Or.inr ⟨congrArg (· * (ofLex a).1) h,mul_le_mul_left k (ofLex a).2⟩

def pair (π : U →* Q) (τ : U →* P) : U →* Q ×ₗ P where
  toFun x := toLex (π x, τ x)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' x y := by rw [map_mul,map_mul]; rfl

omit [CommGroup Q] [CommGroup P] [MulLeftMono Q] [MulRightMono Q]
    [MulLeftMono P] [MulRightMono P] in
lemma lex_ordered (f : Q → P → D) (h : {q | ∃ w, f q w ≠ 0}.IsWF)
    (k : ∀ q, (support (f q)).IsPWO) :
    (support (fun z : Q ×ₗ P => f (ofLex z).1 (ofLex z).2)).IsPWO := by
  apply Set.partiallyWellOrderedOn_iff_exists_lt.mpr
  intro t ht
  let u (n : ℕ) := (ofLex (t n)).1
  let v (n : ℕ) := (ofLex (t n)).2
  have wf : (Set.range u).IsWF := h.mono (by rintro _ ⟨n,rfl⟩; exact ⟨v n,ht n⟩)
  obtain ⟨m,hm⟩ := wf.min_mem (Set.range_nonempty _)
  by_cases hh : ∃ n, m < n ∧ u m < u n
  · obtain ⟨n,hn,he⟩ := hh
    exact ⟨m,n,hn,Prod.Lex.le_iff.mpr (Or.inl he)⟩
  have eq (n : ℕ) : u (m+n+1) = u m := by
    apply le_antisymm (not_lt.mp fun hn => hh ⟨_,by omega,hn⟩)
    rw [hm]
    exact wf.min_le _ (Set.mem_range_self _)
  have hv (n : ℕ) : v (m+n+1) ∈ support (f (u m)) := by
    rw [congrArg f (eq n).symm]
    exact ht _
  obtain ⟨i,j,hij,le⟩ := Set.PartiallyWellOrderedOn.exists_lt (k (u m)) hv
  exact ⟨m+i+1,m+j+1,by omega,Prod.Lex.le_iff.mpr (Or.inr ⟨(eq i).trans (eq j).symm,le⟩)⟩

def iterated (hl : r.Linnell) (π : U →* Q) (τ : U →* P) (d : D) : Series (Q ×ₗ P) D :=
  ⟨fun z => (expand r τ ((expand r π d).val (ofLex z).1)).val (ofLex z).2,
    lex_ordered (fun q => (expand r τ ((expand r π d).val q)).val)
      ((ordered (expand r π d)).isWF.mono (by
        rintro q ⟨w,hw⟩ h
        rw [h,expand_zero hl] at hw
        exact hw rfl))
      (fun _ => ordered _)⟩

variable {π : U →* Q} {τ : U →* P}

omit [LinearOrder Q] [LinearOrder P] [MulLeftMono Q] [MulRightMono Q]
    [MulLeftMono P] [MulRightMono P] in
lemma Piece.coarsen {q : Q} (h : Piece r π q a) (b : P)
    (eq : ∀ x, π x = q → τ x = b) (sub : kernel π ≤ kernel τ) : Piece r τ b a := by
  rcases h with hz|⟨g,hg,ha⟩
  · exact Or.inl hz
  exact Or.inr ⟨g,eq _ hg,div_mono r sub ha⟩

omit [LinearOrder Q] [LinearOrder P] [MulLeftMono Q] [MulRightMono Q]
    [MulLeftMono P] [MulRightMono P] in
lemma Piece.paired {z : Q ×ₗ P} (h : Piece r (pair π τ) z a) :
    Piece r π (ofLex z).1 a ∧ Piece r τ (ofLex z).2 a := by
  constructor
  · refine h.coarsen _ (fun _ e => congrArg (fun w => (ofLex w).1) e) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_kernel π x).mpr (congrArg (fun w => (ofLex w).1)
      (show pair π τ x = 1 from hx))
  refine h.coarsen _ (fun _ e => congrArg (fun w => (ofLex w).2) e) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_kernel τ x).mpr (congrArg (fun w => (ofLex w).2)
    (show pair π τ x = 1 from hx))

lemma iterated_shift (hl : r.Linnell) (hd : d ∈ r.divClosure U) {w : Q ×ₗ P}
    (ha : Piece r (pair π τ) w a) (z : Q ×ₗ P) :
    (iterated hl π τ (d*a)).val z = (iterated hl π τ d).val (z*w⁻¹) * a := by
  change (expand r τ ((expand r π (d*a)).val (ofLex z).1)).val (ofLex z).2 = _
  rw [expand_mul hl π hd ha.inside,expand_piece hl ha.paired.1,coeff_mul_mon,
    expand_mul hl τ (expand_coeff hl π hd _).inside ha.inside,
    expand_piece hl ha.paired.2,coeff_mul_mon]
  rfl

lemma iterated_piece (hl : r.Linnell) {w : Q ×ₗ P} (ha : Piece r (pair π τ) w a)
    (z : Q ×ₗ P) : (iterated hl π τ a).val z = if z = w then a else 0 := by
  change (expand r τ ((expand r π a).val (ofLex z).1)).val (ofLex z).2 = _
  rw [expand_piece hl ha.paired.1,coeff_mon]
  by_cases e : (ofLex z).1 = (ofLex w).1
  · rw [ite_eq_left e,expand_piece hl ha.paired.2,coeff_mon]
    have hw : (ofLex z).2 = (ofLex w).2 ↔ z = w :=
      ⟨fun k => ofLex.injective (Prod.ext e k),fun h => by rw [h]⟩
    simp only [hw]
  have h : z ≠ w := by rintro rfl; exact e rfl
  rw [ite_eq_right e,expand_zero hl,ite_eq_right h]
  rfl

lemma iterated_sum (hl : r.Linnell) (π : U →* Q) (τ : U →* P)
    {I : Type} (S : Finset I) (f : I → D) (h : ∀ i ∈ S, f i ∈ r.divClosure U)
    (z : Q ×ₗ P) :
    (iterated hl π τ (∑ i ∈ S, f i)).val z = ∑ i ∈ S, (iterated hl π τ (f i)).val z := by
  change (expand r τ ((expand r π (∑ i ∈ S, f i)).val (ofLex z).1)).val (ofLex z).2 = _
  rw [expand_sum hl π _ _ h,sum_value,expand_sum hl τ _ _
    (fun i hi => (expand_coeff hl π (h i hi) _).inside),sum_value]
  rfl

lemma iterated_eval (hl : r.Linnell) (x : crossed r (pair π τ)) (z : Q ×ₗ P) :
    (iterated hl π τ (Crossed.eval r _ x)).val z = coeff x z := by
  rw [eval_sum,iterated_sum hl π τ _ _ (fun v _ => (piece x v).inside),Finset.sum_eq_single z]
  · rw [iterated_piece hl (piece x z),ite_eq_left rfl]
  · intro v _ hv
    rw [iterated_piece hl (piece x v),ite_eq_right (Ne.symm hv)]
  intro hz
  rw [iterated_piece hl (piece x z),ite_eq_left rfl,Finsupp.notMem_support_iff.mp hz]

theorem expand_pair (hl : r.Linnell) (π : U →* Q) (τ : U →* P)
    (hd : d ∈ r.divClosure U) :
    expand r (pair π τ) d = iterated hl π τ d := by
  apply (has_fraction hl _ hd).unique hl
  obtain ⟨x,y,hy,he⟩ := clear hl (pair π τ) hd
  refine ⟨x,y,hy,he,Subtype.ext (funext fun z => ?_)⟩
  rw [OrderedSeries.coeff_mul',finsum_eq_sum_of_support_subset _ (s := (coeff y).support)]
  · change (∑ v ∈ (coeff y).support, (iterated hl π τ d).val (z*v⁻¹) * coeff y v) = coeff x z
    rw [← iterated_eval hl x z,← he,eval_sum,Finset.mul_sum,iterated_sum hl π τ _ _
      (fun v _ => Subfield.mul_mem _ hd (piece y v).inside)]
    exact Finset.sum_congr rfl fun v _ => (iterated_shift hl hd (piece y v) z).symm
  exact fun _ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem expand_pair_coeff (hl : r.Linnell) (π : U →* Q) (τ : U →* P)
    (hd : d ∈ r.divClosure U) (z : Q ×ₗ P) :
    (expand r (pair π τ) d).val z =
      (expand r τ ((expand r π d).val (ofLex z).1)).val (ofLex z).2 := by
  rw [expand_pair hl π τ hd]
  rfl

end TwoLink.Algebra.Published.OS
