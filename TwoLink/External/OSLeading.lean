module

public import TwoLink.External.OSFraction

/-!
# Graded supports and leading coefficients

A graded family of additive subgroups is stable under ordered inversion
when the first coefficient has its inverse in the opposite degree. The
proof solves for each coefficient using the earlier coefficients of the
inverse in the order on its support.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries

variable {Q D : Type} [CommGroup Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]
  [DivisionRing D]

def First (s : Series Q D) (q : Q) : Prop := s.val q ≠ 0 ∧ ∀ v, s.val v ≠ 0 → q ≤ v

omit [CommGroup Q] [MulLeftMono Q] [MulRightMono Q] in
lemma first_exists {s : Series Q D} (hs : s ≠ 0) : ∃ q, First s q := by
  have hn := support_nonempty_iff.mpr (show s.val ≠ 0 from fun e => hs (Subtype.ext e))
  have wf := (ordered s).isWF
  exact ⟨_,wf.min_mem hn,fun _ hv => wf.min_le hn hv⟩

structure Layers (Q D : Type) [Group Q] [DivisionRing D] where
  atDegree : Q → AddSubgroup D
  one : (1 : D) ∈ atDegree 1
  mul : ∀ {q u a b}, a ∈ atDegree q → b ∈ atDegree u → a*b ∈ atDegree (q*u)

namespace Layers

variable (T : Layers Q D)

def Has (s : Series Q D) : Prop := ∀ q, s.val q ∈ T.atDegree q

omit [MulLeftMono Q] [MulRightMono Q] in
lemma one_has : T.Has 1 := by
  intro q
  change (mon 1 (1 : D)).val q ∈ _
  rw [coeff_mon]
  split
  · subst q
    exact T.one
  exact AddSubgroup.zero_mem _

omit [MulLeftMono Q] [MulRightMono Q] in
lemma mon_has {q : Q} {a : D} (h : a ∈ T.atDegree q) : T.Has (mon q a) := by
  intro u
  rw [coeff_mon]
  split
  · subst u
    exact h
  exact AddSubgroup.zero_mem _

variable {T} {s t : Series Q D}

omit [MulLeftMono Q] [MulRightMono Q] in
lemma Has.add (hs : T.Has s) (ht : T.Has t) : T.Has (s+t) :=
  fun q => AddSubgroup.add_mem _ (hs q) (ht q)

omit [MulLeftMono Q] [MulRightMono Q] in
lemma Has.neg (hs : T.Has s) : T.Has (-s) :=
  fun q => AddSubgroup.neg_mem _ (hs q)

lemma Has.mul (hs : T.Has s) (ht : T.Has t) : T.Has (s*t) := by
  intro q
  rw [OrderedSeries.coeff_mul,finsum_eq_sum_of_support_subset _
    (s := (finite s t q).toFinset) (fun _ h => (Set.Finite.mem_toFinset (finite s t q)).mpr h)]
  refine AddSubgroup.sum_mem _ fun v _ => ?_
  have e := T.mul (hs v) (ht (v⁻¹*q))
  rwa [mul_inv_cancel_left] at e

lemma Has.inv (hs : T.Has s)
    (lead : ∀ q, First s q → (s.val q)⁻¹ ∈ T.atDegree q⁻¹) : T.Has s⁻¹ := by
  by_cases hz : s = 0
  · rw [hz,inv_zero]
    exact fun q => AddSubgroup.zero_mem _
  obtain ⟨q,hq⟩ := first_exists hz
  intro w
  by_cases hw : s⁻¹.val w = 0
  · rw [hw]
    exact AddSubgroup.zero_mem _
  have wf : (support s⁻¹.val).WellFoundedOn (· < ·) := (ordered s⁻¹).isWF
  refine wf.induction (P := fun w => s⁻¹.val w ∈ T.atDegree w) hw ?_
  intro a ha ih
  let z := q*a
  let f (b : Q) := s.val b * s⁻¹.val (b⁻¹*z)
  let S := (finite s s⁻¹ z).toFinset
  have inS (b : Q) : b ∈ S ↔ s.val b ≠ 0 ∧ s⁻¹.val (b⁻¹*z) ≠ 0 := by
    exact (Set.Finite.mem_toFinset (finite s s⁻¹ z)).trans mul_ne_zero_iff
  have hqS : q ∈ S := (inS q).mpr ⟨hq.1,by rw [show z = q*a from rfl,inv_mul_cancel_left]; exact ha⟩
  have rem : (∑ b ∈ S.erase q, f b) ∈ T.atDegree z := by
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨h₁,h₂⟩ := (inS _).mp hb
    have lt := inv_mul_lt_iff_lt_mul.mpr (mul_lt_mul_left ((hq.2 _ h₁).lt_of_ne hne.symm) a)
    have hm := T.mul (hs b) (ih _ h₂ lt)
    rwa [mul_inv_cancel_left] at hm
  have eq : (∑ b ∈ S, f b) = (1 : Series Q D).val z := by
    rw [← mul_inv_cancel₀ hz,OrderedSeries.coeff_mul]
    exact (finsum_eq_sum_of_support_subset _ (s := S) (fun _ h =>
      (Set.Finite.mem_toFinset (finite s s⁻¹ z)).mpr h)).symm
  have he : f q ∈ T.atDegree z := by
    rw [← Finset.add_sum_erase _ _ hqS] at eq
    rw [eq_sub_of_add_eq eq]
    exact AddSubgroup.sub_mem _ (T.one_has z) rem
  have hm := T.mul (lead q hq) he
  simpa only [f,z,inv_mul_cancel_left,inv_mul_cancel_left₀ hq.1] using hm

end Layers


variable {p : ℕ} {G : Type} [Group G] {U : Subgroup G} {r : Realization p G D}
  {π : U →* Q} {d e : D}

/-- The natural grading by the quotient. -/
def homogeneous (r : Realization p G D) (π : U →* Q) : Layers Q D where
  atDegree := fiber r π
  one := Piece.one_iff.mpr (Subfield.one_mem _)
  mul := fun h k => Piece.mul h k

/-- Every homogeneous component in an ordered expansion belongs to
the division closure of the kernel times a representative. -/
lemma expand_homogeneous (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) :
    (homogeneous r π).Has (expand r π d) := by
  unfold Realization.divClosure at hd
  induction hd using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c,rfl⟩|⟨g,hg,rfl⟩
    · have h : Piece r π 1 (r.k c) := Piece.one_iff.mpr (scalar_mem _ _ _)
      rw [expand_piece hl h]
      exact (homogeneous r π).mon_has h
    · have h := Piece.atom r π ⟨g,hg⟩
      rw [expand_piece hl h]
      exact (homogeneous r π).mon_has h
  | one => rw [expand_one hl]; exact Layers.one_has _
  | add _ _ ha hb h k => rw [expand_add hl _ ha hb]; exact h.add k
  | neg _ ha h => rw [expand_neg hl _ ha]; exact h.neg
  | mul _ _ ha hb h k => rw [expand_mul hl _ ha hb]; exact h.mul k
  | inv _ ha h =>
    rw [expand_inv hl _ ha]
    exact h.inv fun q _ => Piece.inv (h q)

lemma expand_coeff (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) (q : Q) :
    Piece r π q ((expand r π d).val q) := expand_homogeneous hl π hd q

lemma expand_shift (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) (g : U) (q : Q) :
    (expand r π (d * r.ρ g)).val q =
      (expand r π d).val (q * (π g)⁻¹) * r.ρ g := by
  rw [expand_mul hl π hd (rho_mem _ g.property),expand_piece hl (Piece.atom _ π g),coeff_mul_mon]

lemma expand_monomial (hl : r.Linnell) (π : U →* Q) (g : U) (c : ZMod p) :
    expand r π (r.k c * r.ρ g) = mon (π g) (r.k c * r.ρ g) := by
  apply expand_piece hl
  rw [Piece.iff_at g rfl,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  exact scalar_mem _ _ _

/-- In the expansion of an ordinary group-ring polynomial only the
terms of a specified degree can contribute to its coefficient there. -/
lemma expand_sum_coeff (hl : r.Linnell) (π : U →* Q) {I : Type} (S : Finset I)
    (c : I → ZMod p) (u : I → U) (q : Q) :
    (expand r π (∑ i ∈ S, r.k (c i) * r.ρ (u i))).val q =
      ∑ i ∈ S with π (u i) = q, r.k (c i) * r.ρ (u i) := by
  rw [expand_sum hl π _ _ (fun i _ =>
    (r.divClosure U).mul_mem (scalar_mem _ _ _) (rho_mem r (u i).property)),
    sum_value,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand_monomial hl,coeff_mon]
  simp only [eq_comm]

end TwoLink.Algebra.Published.OS
