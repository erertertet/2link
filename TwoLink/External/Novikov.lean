module

public import TwoLink.ParafreeProof.Restriction

/-!
# From ordered fractions to simultaneous Novikov expansions

This file treats the steps from ordered fractions to the claim in the
proof of Theorem 7.1 of Okun–Schreve, *Orders and fibering*. It also
proves the exhaustion argument of Theorem 5.1 from local laws for the
leading coefficients of the inductive rings. The
orderings used here are finite lexicographic flags of integer characters.
Both signs use the same flag. The project requires finite support
*above* each cutoff. To convert signs from the paper, `Before flag false`
orders the support by decreasing coordinates and `Before flag true`
reverses that order. Their expansions and Ore denominators can differ.

We only need the support and coefficient identities from the earlier
Malcev–Neumann construction. In particular, no integral approximation or
Novikov finiteness statement is assumed of those ordered series.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Published.Ordered

open Gradient
open scoped Classical

variable {Q : Type} [Group Q]

abbrev Character (Q : Type) [Group Q] := Q →* Multiplicative ℤ

/-- The first nonzero coordinate is negative. We use the convention
of the project, where Novikov support is finite above every cutoff. -/
def Falls : List (Character Q) → Q → Prop
  | [], _ => False
  | c :: tail, q => ht c q < 0 ∨ (ht c q = 0 ∧ Falls tail q)

/-- Lemma 2.5 for finite lexicographic flags. The characters need not
be independent, and no ambient order on the whole group is needed. -/
theorem approximate (flag : List (Character Q)) (S : Set Q) (hs : S.Finite) :
    ∃ ξ : Character Q, ∀ q ∈ S, Falls flag q → ht ξ q < 0 := by
  induction flag with
  | nil => exact ⟨1,fun _ _ h => False.elim h⟩
  | cons c tail ih =>
    obtain ⟨ψ,hψ⟩ := ih
    obtain ⟨M,hM⟩ := (hs.image (ht ψ)).bddAbove
    let n := M.toNat + 1
    refine ⟨c ^ n * ψ,fun q hq hf => ?_⟩
    have eq : ht (c ^ n * ψ) q = (n : ℤ) * ht c q + ht ψ q := by
      simp [ht,MonoidHom.mul_apply,MonoidHom.pow_apply,toAdd_pow]
    rw [eq]
    rcases hf with hh | ⟨hh,hf⟩
    · have e : ht ψ q ≤ M := hM ⟨q,hq,rfl⟩
      have h := Int.mul_le_mul_of_nonneg_left (show ht c q ≤ -1 by omega)
        (show 0 ≤ (n : ℤ) by omega)
      rw [mul_neg_one] at h
      unfold n at *
      omega
    · rw [hh,mul_zero,zero_add]
      exact hψ q hq hf

def orient (rev : Bool) (x : Q) : Q := if rev then x⁻¹ else x

def sign (rev : Bool) (ξ : Character Q) : Character Q := if rev then ξ⁻¹ else ξ

lemma sign_height (rev : Bool) (ξ : Character Q) (q : Q) :
    ht (sign rev ξ) q = ht ξ (orient rev q) := by
  cases rev <;> simp [orient,sign]

/-- A support recurrence with finitely many permitted predecessors. -/
structure Recurrence (T X Y : Set Q) (R : Q → Q → Prop) : Prop where
  well : T.WellFoundedOn R
  step : ∀ q ∈ T, q ∈ X ∨ ∃ v ∈ T, R v q ∧ ∃ y ∈ Y, v*y = q

/-- The height is bounded above by a height of a numerator term.
A descending chain in the ordered support is ruled out by well-foundedness. -/
lemma Recurrence.bounded {T X Y : Set Q} {R : Q → Q → Prop} (h : Recurrence T X Y R)
    (hx : X.Finite) (ξ : Character Q) (neg : ∀ y ∈ Y, ht ξ y < 0) :
    ∃ m : ℤ, ∀ q ∈ T, ht ξ q < m := by
  obtain ⟨B,hB⟩ := (hx.image (ht ξ)).bddAbove
  refine ⟨B+1,fun q hq => h.well.induction (P := fun x => ht ξ x < B+1) hq ?_⟩
  intro a ha ih
  rcases h.step a ha with hx | ⟨v,hv,e,y,hy,rfl⟩
  · have lb : ht ξ a ≤ B := hB ⟨a,hx,rfl⟩
    omega
  · have := ih v hv e
    have := neg y hy
    rw [ht_mul]
    omega

/-- Lemma 3.3 at the level of supports. At a fixed cutoff only
finitely many generations of predecessors can contribute. -/
theorem Recurrence.finite {T X Y : Set Q} {R : Q → Q → Prop} (h : Recurrence T X Y R)
    (hx : X.Finite) (hy : Y.Finite) (ξ : Character Q) (neg : ∀ y ∈ Y, ht ξ y < 0)
    (m : ℤ) : {q | q ∈ T ∧ m ≤ ht ξ q}.Finite := by
  obtain ⟨B,hB⟩ := h.bounded hx ξ neg
  have stage (n : ℕ) : {q | q ∈ T ∧ B-n ≤ ht ξ q}.Finite := by
    induction n with
    | zero =>
      apply (Set.finite_empty (α := Q)).subset
      rintro q ⟨hq,h⟩
      have := hB q hq
      omega
    | succ n ih =>
      apply (hx.union (ih.image2 (· * ·) hy)).subset
      rintro q ⟨hq,hgt⟩
      rcases h.step q hq with e | ⟨v,hv,_,y,hyy,rfl⟩
      · exact Or.inl e
      · rw [ht_mul] at hgt
        have := neg y hyy
        exact Or.inr ⟨v,⟨hv,by omega⟩,y,hyy,rfl⟩
  apply (stage (B-m).toNat).subset
  rintro q ⟨hq,he⟩
  exact ⟨hq,by omega⟩

/-- The flag detects the order of every pair of distinct elements.
For a lattice these characters can be taken to be coordinate projections. -/
def Separates (flag : List (Character Q)) : Prop :=
  ∀ u v : Q, u ≠ v → Falls flag (u*v⁻¹) ∨ Falls flag (v*u⁻¹)

variable {flag : List (Character Q)} {D : Type} [DivisionRing D]

lemma Separates.both (h : Separates flag) (rev : Bool) {u v : Q} (hne : u ≠ v) :
    Falls flag (orient rev (u*v⁻¹)) ∨ Falls flag (orient rev (v*u⁻¹)) := by
  cases rev
  · exact h _ _ hne
  · simpa [orient] using h _ _ (Ne.symm hne)

def Respects (flag : List (Character Q)) (S : Set Q) (ξ : Character Q) : Prop :=
  ∀ q ∈ S, Falls flag q → ht ξ q < 0

/-- The comparison relation in the chosen orientation. -/
def Before (flag : List (Character Q)) (rev : Bool) (v q : Q) : Prop :=
  Falls flag (orient rev (v⁻¹*q))

/-- Coefficients include the section monomials, so clearing an Ore
denominator on the right gives an ordinary convolution formula in D,
even for twisted crossed products. -/
def RightFraction (b : Q → D) : Prop :=
  ∃ x y : Q →₀ D, y ≠ 0 ∧ ∀ q, (∑ v ∈ y.support, b (q*v⁻¹) * y v) = x q

lemma RightFraction.recur {b : Q → D} (hb : RightFraction b)
    (sep : Separates flag) (rev : Bool)
    (wf : (Function.support b).WellFoundedOn (Before flag rev)) :
    ∃ X Y : Set Q, X.Finite ∧ Y.Finite ∧ (∀ y ∈ Y, Falls flag (orient rev y)) ∧
      Recurrence (Function.support b) X Y (Before flag rev) := by
  obtain ⟨x,y,hy,he⟩ := hb
  let pairs := Set.image2 (fun d e : Q => orient rev (d*e⁻¹))
    (↑y.support : Set Q) (↑y.support : Set Q)
  have hp : pairs.Finite := y.support.finite_toSet.image2 _ y.support.finite_toSet
  obtain ⟨ξ,hξ⟩ := approximate flag pairs hp
  obtain ⟨e,he',maximal⟩ := y.support.exists_max_image (ht (sign rev ξ))
    (Finsupp.support_nonempty_iff.mpr hy)
  have falls (d : Q) (hd : d ∈ y.support) (hne : d ≠ e) :
      Falls flag (orient rev (d*e⁻¹)) := by
    rcases sep.both rev hne with h | h
    · exact h
    have hm := maximal _ hd
    have hc := hξ (orient rev (e*d⁻¹)) ⟨e,he',d,hd,rfl⟩ h
    rw [← sign_height,ht_mul,ht_inv] at hc
    omega
  let X := (fun a => a*e⁻¹) '' (↑x.support : Set Q)
  let Y := (fun a => a*e⁻¹) '' ((↑y.support : Set Q) \ {e})
  refine ⟨X,Y,x.support.finite_toSet.image _,y.support.finite_toSet.sdiff.image _,?_,wf,?_⟩
  · rintro _ ⟨d,⟨hd,hn⟩,rfl⟩
    exact falls _ hd hn
  intro q hq
  by_cases hx : x (q*e) = 0
  · right
    have hex : ∃ d ∈ y.support, d ≠ e ∧ b (q*e*d⁻¹) ≠ 0 := by
      by_contra! hn
      have h := he (q*e)
      rw [Finset.sum_eq_single e (fun d hd hne => by rw [hn d hd hne,zero_mul])
        (fun hn => (hn he').elim),mul_inv_cancel_right,hx] at h
      exact mul_ne_zero hq (Finsupp.mem_support_iff.mp he') h
    obtain ⟨d,hd,hn,hb⟩ := hex
    have hm : q*e*d⁻¹*(d*e⁻¹) = q := by group
    refine ⟨q*e*d⁻¹,hb,?_,d*e⁻¹,⟨d,⟨hd,hn⟩,rfl⟩,hm⟩
    unfold Before
    rw [inv_mul_eq_of_eq_mul hm.symm]
    exact falls d hd hn
  exact Or.inl ⟨q*e,Finsupp.mem_support_iff.mpr hx,mul_inv_cancel_right _ _⟩

/-- A single denominator imposes only finitely many sign conditions
on a suitable integral character. -/
theorem RightFraction.finite_tests {b : Q → D} (hb : RightFraction b)
    (sep : Separates flag) (rev : Bool)
    (wf : (Function.support b).WellFoundedOn (Before flag rev)) :
    ∃ S : Set Q, S.Finite ∧ ∀ ξ, Respects flag S ξ → ∀ m : ℤ,
      {q | b q ≠ 0 ∧ m ≤ ht (sign rev ξ) q}.Finite := by
  obtain ⟨X,Y,hx,hy,hf,rec⟩ := hb.recur sep rev wf
  refine ⟨orient rev '' Y,hy.image _,fun ξ e => rec.finite hx hy _ (fun y h => ?_)⟩
  rw [sign_height]
  exact e _ ⟨y,h,rfl⟩ (hf _ h)

variable {p : ℕ} {G J : Type} [Group G] {H : Subgroup G}
  {r : Realization p G D} {π : H →* Q} {rev : Bool}

/-- Data retained from an ordered Malcev–Neumann expansion over the
quotient Q. Its well-founded support is measured in Q only. Coefficients
there are finite group-ring expressions on fibres of π. The only
multiplication retained for arbitrary factors is inclusion of supports.

This structure does not contain a character, a cutoff, or a choice of
a finite family of elements for approximation. -/
structure Chart (r : Realization p G D) {H : Subgroup G} (π : H →* Q)
    (flag : List (Character Q)) (rev : Bool) where
  L : Subring D
  inside : ∀ b : L, (b : D) ∈ r.divClosure H
  contains : ∀ c (h : H), r.k c * r.ρ h ∈ L
  valAt : H → L →+ ZMod p
  unit : ∀ h, valAt h 1 = if h = 1 then 1 else 0
  shift : ∀ h (b : L) c (g : H),
    valAt h (b * ⟨_,contains c g⟩) = valAt (h*g⁻¹) b * c
  mul : ∀ (a b : L) h, valAt h (a*b) ≠ 0 →
    ∃ u v, valAt u a ≠ 0 ∧ valAt v b ≠ 0 ∧ u*v = h
  fibre : ∀ (b : L) q, {h | valAt h b ≠ 0 ∧ π h = q}.Finite
  coeff : L → Q → D
  detects : ∀ (b : L) q, coeff b q ≠ 0 ↔ ∃ h, valAt h b ≠ 0 ∧ π h = q
  ordered : ∀ b : L, (Function.support (coeff b)).WellFoundedOn (Before flag rev)
  ore : ∀ b : L, RightFraction (coeff b)

namespace Chart

variable (C : Chart r π flag rev)

def Good (χ : Character H) (b : C.L) : Prop :=
  ∀ m : ℤ, {h | C.valAt h b ≠ 0 ∧ m ≤ ht χ h}.Finite

theorem good_tests (sep : Separates flag) (b : C.L) :
    ∃ S : Set Q, S.Finite ∧ ∀ ξ, Respects flag S ξ →
      C.Good ((sign rev ξ).comp π) b := by
  obtain ⟨S,hS,he⟩ := (C.ore b).finite_tests sep rev (C.ordered b)
  refine ⟨S,hS,fun ξ hξ m => Set.Finite.of_finite_fibers π ?_ ?_⟩
  · apply (he ξ hξ m).subset
    rintro q ⟨u,⟨hu,hh⟩,rfl⟩
    exact ⟨(C.detects b _).mpr ⟨u,hu,rfl⟩,hh⟩
  · intro q _
    exact (C.fibre b q).subset (fun h hh => ⟨hh.1.1,hh.2⟩)

lemma Good.bounded {C : Chart r π flag rev} {χ : Character H} {b : C.L}
    (h : C.Good χ b) : ∃ M : ℤ, ∀ u, C.valAt u b ≠ 0 → ht χ u ≤ M := by
  obtain ⟨M,hM⟩ := ((h 0).image (ht χ)).bddAbove
  refine ⟨max M 0,fun u hu => ?_⟩
  by_cases e : 0 ≤ ht χ u
  · exact le_trans (hM ⟨u,⟨hu,e⟩,rfl⟩) (le_max_left _ _)
  omega

lemma Good.mul {C : Chart r π flag rev} {χ : Character H} {a b : C.L}
    (ha : C.Good χ a) (hb : C.Good χ b) : C.Good χ (a*b) := by
  obtain ⟨M,hM⟩ := ha.bounded
  obtain ⟨N,hN⟩ := hb.bounded
  intro m
  apply ((ha (m-N)).image2 (· * ·) (hb (m-M))).subset
  rintro _ ⟨hne,hgt⟩
  obtain ⟨u,v,hu,hv,rfl⟩ := C.mul _ _ _ hne
  have := hM u hu
  have := hN v hv
  rw [ht_mul] at hgt
  exact ⟨u,⟨hu,by omega⟩,v,⟨hv,by omega⟩,rfl⟩

lemma Good.add {C : Chart r π flag rev} {χ : Character H} {a b : C.L}
    (ha : C.Good χ a) (hb : C.Good χ b) : C.Good χ (a+b) := by
  intro m
  apply ((ha m).union (hb m)).subset
  rintro u ⟨hne,hgt⟩
  rw [map_add] at hne
  by_cases e : C.valAt u a = 0
  · exact Or.inr ⟨fun h => hne (by rw [e,h,add_zero]),hgt⟩
  exact Or.inl ⟨e,hgt⟩

lemma Good.neg {C : Chart r π flag rev} {χ : Character H} {b : C.L}
    (h : C.Good χ b) : C.Good χ (-b) := by
  intro m
  simpa only [map_neg,ne_eq,neg_eq_zero] using h m

variable (χ : Character H)

/-- Only the Novikov summable part of the chart needs to be retained.
This also proves simultaneous closure under arbitrary products and sums. -/
def summable : Subring D where
  carrier := {x | ∃ h : x ∈ C.L, C.Good χ ⟨x,h⟩}
  zero_mem' := ⟨C.L.zero_mem, show C.Good χ 0 from fun m => by simp⟩
  one_mem' := by
    refine ⟨C.L.one_mem,show C.Good χ 1 from ?_⟩
    intro m
    apply (Set.finite_singleton (1 : H)).subset
    rintro u ⟨hu,_⟩
    by_contra h
    exact hu (by rw [C.unit,ite_eq_right (show u ≠ 1 from h)])
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨C.L.add_mem ha hb,ea.add eb⟩
  mul_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨C.L.mul_mem ha hb,ea.mul eb⟩
  neg_mem' := by
    rintro a ⟨ha,ea⟩
    exact ⟨C.L.neg_mem ha,ea.neg⟩

def includeSummable : C.summable χ →+ C.L where
  toFun b := ⟨b.val,b.property.choose⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma atom_summable (c : ZMod p) (h : H) : r.k c * r.ρ h ∈ C.summable χ := by
  refine ⟨C.contains c h,fun m => (Set.finite_singleton h).subset ?_⟩
  rintro u ⟨hu,_⟩
  by_contra ne
  have eq := C.shift u 1 c h
  rw [one_mul,C.unit,ite_eq_right (mt mul_inv_eq_one.mp (show u ≠ h from ne)),zero_mul] at eq
  exact hu eq

/-- Turn a chosen character on H into the exact coefficient structure
requested by the matrix restriction argument. -/
def expand : Expansion r χ where
  L := C.summable χ
  inside b := C.inside (C.includeSummable χ b)
  contains := C.atom_summable χ
  valAt h := (C.valAt h).comp (C.includeSummable χ)
  unit := C.unit
  shift h b := C.shift h (C.includeSummable χ b)
  finite b := b.property.choose_spec

end Chart

variable [H.Normal] [H.FiniteIndex]

/-- A change of section only introduces monomial factors in H.
Thus an ordered expansion in one section suffices for all sections. -/
lemma change_section {χ : Character H} {E : Expansion r χ} {s : Section H}
    {b : J → D} (h : E.Admits s b) (t : Section H) : E.Admits t b := by
  let _ := Fintype.ofFinite (G ⧸ H)
  intro a j
  obtain ⟨f,hf⟩ := E.translate s h (t.rep a) j
  refine ⟨fun k => f k * E.atom 1 (t.part (s.rep k)),?_⟩
  rw [← hf]
  change (∑ k, ((f k * E.atom 1 (t.part (s.rep k)) : E.L) : D) * r.ρ (t.rep k)) =
    ∑ k, (f k : D) * r.ρ (s.rep k)
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (t.part (s.rep k) : G) * t.rep k = s.rep k := by
    simpa only [s.right] using t.part_reverse (s.rep k)
  rw [Subring.coe_mul,E.coe_atom,map_one,one_mul,mul_assoc,← map_mul,he]

namespace Chart

variable (C : Chart r π flag rev) (s : Section H)

/-- The right multiplication matrix of an individual element has
entries in the ordered ring, in the chosen section. -/
def Represents (d : D) : Prop :=
  let _ := Fintype.ofFinite (G ⧸ H)
  ∀ a : G ⧸ H, ∃ f : (G ⧸ H) → C.L,
    (∑ k, (f k : D) * r.ρ (s.rep k)) = r.ρ (s.rep a) * d

lemma tests [Finite J] (sep : Separates flag) (b : J → D)
    (hb : ∀ j, C.Represents s (b j)) :
    ∃ S : Set Q, S.Finite ∧ ∀ ξ, Respects flag S ξ →
      ∀ t : Section H, (C.expand ((sign rev ξ).comp π)).Admits t b := by
  let _ := Fintype.ofFinite (G ⧸ H)
  unfold Represents at hb
  choose f hf using hb
  choose U hu uh using fun j a k => C.good_tests sep (f j a k)
  let S := ⋃ j, ⋃ a, ⋃ k, U j a k
  have fin : S.Finite := Set.finite_iUnion fun j =>
    Set.finite_iUnion fun a => Set.finite_iUnion (hu j a)
  refine ⟨S,fin,fun ξ e t => change_section (s := s) ?_ t⟩
  intro a j
  have hc (k : G ⧸ H) := uh j a k ξ (fun q hq =>
    e q (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨a,k,hq⟩⟩))
  exact ⟨fun k => ⟨(f j a k : D),⟨(f j a k).property,hc k⟩⟩,hf j a⟩

end Chart

/-- Data at a single stage. The two orders use opposite orientations
of the same flag. The chosen section is independent of all tested elements. -/
structure Stage (r : Realization p G D) (H : Subgroup G) [H.Normal] where
  Q : Type
  group : Group Q
  π : H →* Q
  flag : List (Character Q)
  sep : Separates flag
  sectionH : Section H
  charts : ∀ rev : Bool, Chart r π flag rev

attribute [local instance] Stage.group

namespace Stage

variable (M : Stage r H)

def Represents (d : D) : Prop :=
  ∀ rev, (M.charts rev).Represents M.sectionH d

theorem simultaneous [Finite J] {b : J → D} (h : ∀ j, M.Represents (b j)) :
    ∃ χ : Character H, ∀ s : Section H, (∃ E : Expansion r χ, E.Admits s b) ∧
      (∃ E : Expansion r χ⁻¹, E.Admits s b) := by
  obtain ⟨S,hS,eS⟩ := (M.charts false).tests M.sectionH M.sep b (fun j => h j false)
  obtain ⟨T,hT,eT⟩ := (M.charts true).tests M.sectionH M.sep b (fun j => h j true)
  obtain ⟨ξ,hξ⟩ := approximate M.flag _ (hS.union hT)
  refine ⟨ξ.comp M.π,fun s => ⟨⟨_,eS ξ (fun q hq => hξ q (Or.inl hq)) s⟩,?_⟩⟩
  rw [← MonoidHom.inv_comp]
  exact ⟨_,eT ξ (fun q hq => hξ q (Or.inr hq)) s⟩

end Stage

/-- An intermediate consequence of the invariant ring construction.
Each individual element must eventually occur in ordered rings at
all later levels. No choice of integral direction occurs in this input. -/
def Exhaustion : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (C : RFRS G) (p : ℕ) [Fact p.Prime]
    (D : Type) [DivisionRing D] (r : Realization p G D), r.Linnell →
    ∃ M : ∀ n : ℕ, Stage r (C.H n),
      ∀ d : D, ∀ᶠ n in Filter.atTop, (M n).Represents d

/-- The specific Okun–Schreve input of the main proof follows from
the ordered stage construction, including simultaneity, integrality,
both signs, and all choices of section. -/
theorem okunSchreve_of_exhaustion (h : Exhaustion) : OkunSchreve := by
  intro G _ _ chain p _ D _ r hl J _ b
  obtain ⟨M,hm⟩ := h G chain p D r hl
  have hs : ∀ᶠ n in Filter.atTop, ∀ j, (M n).Represents (b j) :=
    Filter.eventually_all.mpr (fun j => hm (b j))
  obtain ⟨n,hn⟩ := hs.exists
  exact ⟨n,(M n).simultaneous hn⟩

/-! ## Exhaustion by inductive rings

Write R n j for the paper's ring at level j of the tower stopped at n.
The diagonal consists of finite sums over K n. The leading coefficients
at level j depend on the possible orders at that level, and are independent
of the stopping depth. Finiteness of all possible leading coefficients
follows from a common fraction in all orders. We retain the local inverse
criterion in Lemma 4.1(2) and the behaviour on finite sums. -/

open Filter

variable {A : RFRS G}

/-- At large levels any fixed finite set has distinct right cosets. -/
theorem eventually_distinct (A : RFRS G) (S : Finset G) :
    ∀ᶠ n in atTop, ∀ u ∈ S, ∀ v ∈ S, u*v⁻¹ ∈ A.H n → u = v := by
  refine S.finite_toSet.eventually_all.mpr fun u _ =>
    S.finite_toSet.eventually_all.mpr fun v _ => ?_
  by_cases h : u = v
  · exact Eventually.of_forall fun _ _ => h
  have hn : ¬∀ n, u*v⁻¹ ∈ A.H n := fun he => h (mul_inv_eq_one.mp (A.separating _ he))
  obtain ⟨m,hm⟩ := not_forall.mp hn
  exact (eventually_ge_atTop m).mono fun n le e =>
    (hm ((antitone_nat_of_succ_le A.down) le e)).elim

/-- One Ore presentation works in all orders. The coefficient at a
quotient element includes its section monomial. To recover the leading
coefficient, remove that monomial on the right. -/
def CommonFraction (S : Set D) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (x y : Q →₀ D) (rep : Q → D), y ≠ 0 ∧
    ∀ a ∈ S, ∃ (_ : LinearOrder Q) (_ : MulLeftStrictMono Q) (_ : MulRightStrictMono Q)
      (b : Q → D) (u : Q), b u ≠ 0 ∧ (∀ w, b w ≠ 0 → u ≤ w) ∧
      (∀ q, (∑ v ∈ y.support, b (q*v⁻¹) * y v) = x q) ∧ a = b u * (rep u)⁻¹

/-- Lemma 4.1(1). In each order, the lowest term of the series times
the lowest denominator term is precisely the lowest numerator term.
Their two finite supports thus control all possible leading coefficients. -/
theorem CommonFraction.finite {S : Set D} (h : CommonFraction S) : S.Finite := by
  obtain ⟨Q,grp,x,y,rep,hy,h⟩ := h
  apply (x.support.finite_toSet.image2
    (fun v w => x v * (y w)⁻¹ * (rep (v*w⁻¹))⁻¹) y.support.finite_toSet).subset
  intro a ha
  obtain ⟨ord,ml,mr,b,u,hb,hu,he,rfl⟩ := h a ha
  obtain ⟨w,hw,hmin⟩ := y.support.exists_min_image id (Finsupp.support_nonempty_iff.mpr hy)
  have hw' := Finsupp.mem_support_iff.mp hw
  have eq : b u * y w = x (u*w) := by
    have hm := he (u*w)
    rw [Finset.sum_eq_single_of_mem w hw,mul_inv_cancel_right] at hm
    · exact hm
    intro v hv hn
    have hlt : u*w*v⁻¹ < u :=
      mul_inv_lt_iff_lt_mul.mpr (mul_lt_mul_right (lt_of_le_of_ne (hmin v hv) hn.symm) u)
    have hz : b (u*w*v⁻¹) = 0 := by
      by_contra hne
      exact hlt.not_ge (hu _ hne)
    rw [hz,zero_mul]
  refine ⟨u*w,Finsupp.mem_support_iff.mpr (eq ▸ mul_ne_zero hb hw'),w,hw,?_⟩
  simp only [← eq,mul_inv_cancel_right₀ hw',mul_inv_cancel_right]

/-- The local inductive ring data. The piece law says that the leading
coefficient of a finite sum is obtained by selecting terms and translating
their group indices on the right by a single representative inverse. -/
structure Tower (A : RFRS G) (r : Realization p G D) where
  K : ℕ → Subgroup G
  start : K 0 = ⊤
  sub : ∀ i, K i ≤ A.H i
  R : ℕ → ℕ → Subring D
  next : ∀ n i, i ≤ n → R n i ≤ R (n+1) i
  scalars : ∀ n c, r.k c ∈ R n n
  atoms : ∀ n g, g ∈ K n → r.ρ g ∈ R n n
  diagonal : ∀ n d, d ∈ R n n → ∃ (S : Finset G) (c : G → ZMod p),
    (∀ v ∈ S, v ∈ K n) ∧ d = ∑ v ∈ S, r.k (c v) * r.ρ v
  lead : ℕ → D → Set D
  fraction : ∀ n i, i < n → ∀ d ∈ R n i, d ≠ 0 → CommonFraction (lead i d)
  lower : ∀ n i, i < n → ∀ d ∈ R n i, d ≠ 0 →
    ∀ a ∈ lead i d, a ∈ R n (i+1)
  invert : ∀ n i, i < n → ∀ d ∈ R n i, d ≠ 0 →
    (∀ a ∈ lead i d, a⁻¹ ∈ R n (i+1)) → d⁻¹ ∈ R n i
  piece : ∀ i (S : Finset G) (c : G → ZMod p) (u : G → G),
    (∀ v ∈ S, u v ∈ K i) → ∀ d, d ≠ 0 → d = ∑ v ∈ S, r.k (c v) * r.ρ (u v) →
      ∀ a ∈ lead i d, ∃ (s : Finset G) (g : G), s ⊆ S ∧
        (∀ v ∈ s, u v * g⁻¹ ∈ K (i+1)) ∧ a = ∑ v ∈ s, r.k (c v) * r.ρ (u v * g⁻¹)

namespace Tower

variable (T : Tower A r)

lemma mono {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : T.R j i ≤ T.R n i := by
  induction n, hjn using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih => exact le_trans ih (T.next _ _ (hij.trans h))

variable [Fact p.Prime]

/-- If the terms of a finite sum already lie in distinct cosets at
depth n, each successive coefficient has this same property. At depth n
there is at most one term left, and its inverse is again a monomial. -/
lemma separated_inv {n i : ℕ} (h : i ≤ n) (S : Finset G) (c : G → ZMod p) (u : G → G)
    (hs : ∀ v ∈ S, u v ∈ T.K i)
    (sep : ∀ v ∈ S, ∀ w ∈ S, u v * (u w)⁻¹ ∈ A.H n → v = w)
    (d : D) (hd : d ∈ T.R n i) (he : d = ∑ v ∈ S, r.k (c v) * r.ρ (u v)) :
    d⁻¹ ∈ T.R n i := by
  induction h using Nat.decreasingInduction generalizing S u d with
  | self =>
    by_cases hS : S.Nonempty
    · obtain ⟨v,hv⟩ := hS
      have hu := hs v hv
      rw [he,Finset.sum_eq_single_of_mem v hv,mul_inv_rev,← map_inv,← map_inv₀]
      · exact (T.R n n).mul_mem (T.atoms n _ ((T.K n).inv_mem hu)) (T.scalars _ _)
      · intro w hw ne
        exact (ne (sep w hw v hv ((T.sub n) ((T.K n).mul_mem (hs w hw)
          ((T.K n).inv_mem hu))))).elim
    · rw [he,Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty,inv_zero]
      exact (T.R n n).zero_mem
  | of_succ i h ih =>
    by_cases hz : d = 0
    · rw [hz,inv_zero]
      exact (T.R n i).zero_mem
    refine T.invert _ _ h d hd hz fun a ha => ?_
    obtain ⟨s,g,hsub,hmem,eq⟩ := T.piece _ S c u hs d hz he a ha
    refine ih s (fun v => u v * g⁻¹) hmem ?_ a (T.lower _ _ h d hd hz a ha) eq
    intro v hv w hw hh
    apply sep _ (hsub hv) _ (hsub hw)
    simpa [mul_assoc] using hh

/-- Inverses at a fixed level can be obtained by increasing the stopping
depth. Only finitely many leading coefficients have to be handled at once. -/
lemma eventually_inv {j i : ℕ} (h : i ≤ j) (d : D) (hd : d ∈ T.R j i) :
    ∀ᶠ n in atTop, d⁻¹ ∈ T.R n i := by
  induction h using Nat.decreasingInduction generalizing d with
  | self =>
    obtain ⟨S,c,hs,he⟩ := T.diagonal j d hd
    refine ((eventually_ge_atTop j).and (eventually_distinct A S)).mono fun n hn => ?_
    exact T.separated_inv hn.1 S c id hs hn.2 d (T.mono le_rfl hn.1 hd) he
  | of_succ i h ih =>
    by_cases hz : d = 0
    · rw [hz,inv_zero]
      exact Eventually.of_forall fun n => (T.R n i).zero_mem
    have ha : ∀ᶠ n in atTop, ∀ a ∈ T.lead i d, a⁻¹ ∈ T.R n (i+1) :=
      (T.fraction _ _ h d hd hz).finite.eventually_all.mpr fun a e =>
        ih a (T.lower _ _ h d hd hz a e)
    exact ((eventually_ge_atTop j).and ha).mono fun n hn =>
      T.invert n i (h.trans_le hn.1) d (T.mono h.le hn.1 hd) hz hn.2

/-- Theorem 5.1 from the local leading coefficient laws. Every element of
the division closure lies in every sufficiently deep inductive ring. -/
theorem exhausted (hl : r.Linnell) (d : D) : ∀ᶠ n in atTop, d ∈ T.R n 0 := by
  have h : d ∈ r.divClosure ⊤ := by rw [hl.generated]; exact Subfield.mem_top d
  unfold Realization.divClosure at h
  induction h using Subfield.closure_induction with
  | mem x hx =>
    apply Eventually.of_forall
    intro n
    apply T.mono (i := 0) le_rfl (Nat.zero_le n)
    rcases hx with ⟨c,rfl⟩ | ⟨g,_,rfl⟩
    · exact T.scalars 0 c
    · exact T.atoms 0 g (by rw [T.start]; exact Subgroup.mem_top _)
  | one => exact Eventually.of_forall fun n => (T.R n 0).one_mem
  | add _ _ _ _ hx hy => exact (hx.and hy).mono fun n hn => (T.R n 0).add_mem hn.1 hn.2
  | neg _ _ hx => exact hx.mono fun n hn => (T.R n 0).neg_mem hn
  | mul _ _ _ _ hx hy => exact (hx.and hy).mono fun n hn => (T.R n 0).mul_mem hn.1 hn.2
  | inv x _ hx =>
    obtain ⟨j,hj⟩ := hx.exists
    exact T.eventually_inv (Nat.zero_le j) x hj

/-- The one-sided restriction needed from Theorem 5.2 and the
ordered-series embeddings. It concerns the element itself in one fixed
section, before passing to right multiplication matrices. -/
def Restricts (M : ∀ n, Stage r (A.H n)) : Prop :=
  ∀ n, let _ := Fintype.ofFinite (G ⧸ A.H n)
    ∀ d ∈ T.R n 0, ∀ rev, ∃ f : (G ⧸ A.H n) → ((M n).charts rev).L,
      (∑ k, (f k : D) * r.ρ ((M n).sectionH.rep k)) = d

omit [Fact p.Prime] in
theorem represents {M : ∀ n, Stage r (A.H n)} (h : T.Restricts M)
    {n : ℕ} {d : D} (hd : d ∈ T.R n 0) : (M n).Represents d := by
  intro rev a
  have hm : r.ρ ((M n).sectionH.rep a) ∈ T.R n 0 :=
    T.mono le_rfl (Nat.zero_le n) (T.atoms 0 _ (by rw [T.start]; exact Subgroup.mem_top _))
  exact h n _ ((T.R n 0).mul_mem hm hd) rev

end Tower

/-- Remaining construction of the invariant rings, with local leading
coefficient laws and their finite-index restriction into ordered charts. -/
def InvariantRings : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (A : RFRS G) (p : ℕ) [Fact p.Prime]
    (D : Type) [DivisionRing D] (r : Realization p G D), r.Linnell →
    ∃ (T : Tower A r) (M : ∀ n, Stage r (A.H n)), T.Restricts M

theorem exhaustion_of_invariantRings (h : InvariantRings) : Exhaustion := by
  intro G _ _ A p _ D _ r hl
  obtain ⟨T,M,hm⟩ := h G A p D r hl
  exact ⟨M,fun d => (T.exhausted hl d).mono fun _ hd => T.represents hm hd⟩

theorem okunSchreve_of_invariantRings (h : InvariantRings) : OkunSchreve :=
  okunSchreve_of_exhaustion (exhaustion_of_invariantRings h)

end TwoLink.Algebra.Published.Ordered
