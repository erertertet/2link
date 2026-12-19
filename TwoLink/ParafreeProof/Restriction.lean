module

public import TwoLink.ParafreeProof.Expansion
public import TwoLink.ParafreeProof.RightRegular

/-!
# From simultaneous expansion of elements to an inverse on the regular basis

The only external input in this file concerns a finite list of
division-ring elements, the Claim in Okun–Schreve. The subgroup belongs
to the chosen RFRS sequence, as in their proof.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published

open scoped Classical
open Fox

variable {p : ℕ} {G D I J : Type} [Group G] [DivisionRing D]
  {H : Subgroup G} [H.Normal] {ξ : H →* Multiplicative ℤ}
  {r : Realization p G D}

namespace Expansion

variable (E : Expansion r ξ) (s : Section H)

/-- The entries of each right multiplication matrix in the section
basis lie in the common subring admitting Novikov expansions. -/
def Admits [H.FiniteIndex] (b : J → D) : Prop :=
  let _ := Fintype.ofFinite (G ⧸ H)
  ∀ (a : G ⧸ H) (j : J), ∃ f : E.Row, E.evaluate s f = r.ρ (s.rep a) * b j

lemma translate [H.FiniteIndex] {b : J → D} (h : E.Admits s b) (u : G) (j : J) :
    let _ := Fintype.ofFinite (G ⧸ H)
    ∃ f : E.Row, E.evaluate s f = r.ρ u * b j := by
  let _ := Fintype.ofFinite (G ⧸ H)
  obtain ⟨f,hf⟩ := h (QuotientGroup.mk' H u) j
  refine ⟨fun a => E.atom 1 (s.part u) * f a,?_⟩
  calc
    _ = r.ρ (s.part u) * E.evaluate s f := by
      simp only [evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.mul_sum,Subring.coe_mul,
        coe_atom,map_one,one_mul,mul_assoc]
    _ = _ := by rw [hf,← mul_assoc,← map_mul,s.part_reverse]

variable [Fintype I] [DecidableEq I]

/-- A row times column j of the matrix. -/
def column (f : I → E.Row) (A : Block p G I) (j : I) : E.Row :=
  ∑ i : I, ∑ e ∈ (A i).support, if e.2 = j then E.move s (f i) (A i e) e.1 else 0

lemma evaluate_column [Fintype (G ⧸ H)] (f : I → E.Row) (A : Block p G I) (j : I) :
    E.evaluate s (E.column s f A j) = ∑ i, E.evaluate s (f i) * r.matrix A i j := by
  simp only [column,Realization.matrix,Matrix.of_apply,Finsupp.sum,map_sum,apply_ite,
    map_zero,E.evaluate_move,Finset.mul_sum,mul_zero]

def sequence (f : I → E.Row) (u : G × I) : ZMod p := E.read s u.1 (f u.2)

lemma read_column (f : I → E.Row) (A : Block p G I) (v : G × I) :
    E.read s v.1 (E.column s f A v.2) = ∑ᶠ u, E.sequence s f u * entry A u v := by
  rw [col_eval]
  simp only [column,map_sum,apply_ite,map_zero,read_move,sequence]

omit [DecidableEq I] in
lemma sequence_finite [H.FiniteIndex] (f : I → E.Row) (m : ℤ) :
    {u | E.sequence s f u ≠ 0 ∧ m ≤ s.height ξ u}.Finite := by
  apply (Set.finite_iUnion (fun i => (E.read_finite s (f i) m).image
    (fun v => (v,i)))).subset
  exact fun u hu => Set.mem_iUnion.mpr ⟨u.2,u.1,hu,rfl⟩

/-- Expand one inverse matrix, and verify every coefficient of BA = 1. -/
theorem inverse_rows [H.FiniteIndex] (hl : r.Linnell) (A : Block p G I)
    (B : Matrix I I D) (hB : B * r.matrix A = 1)
    (h : E.Admits s (fun w : I × I => B w.1 w.2)) : InverseRows A s ξ := by
  let _ := Fintype.ofFinite (G ⧸ H)
  intro z
  choose f hf using fun i => E.translate s h z.1 (z.2,i)
  refine ⟨E.sequence s f,E.sequence_finite s f,fun v => ?_⟩
  have he : E.column s f A v.2 = if z.2 = v.2 then E.basis s z.1 else 0 := by
    apply E.evaluate_injective s hl
    rw [E.evaluate_column]
    simp only [hf,mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,hB,Matrix.one_apply,
      apply_ite,E.evaluate_basis,map_zero,mul_one,mul_zero]
    split <;> simp_all only
  rw [← E.read_column,he]
  by_cases e : z.2 = v.2
  · simp [e,Prod.ext_iff,E.read_basis]
  · simp [e,Prod.ext_iff,Ne.symm e]

end Expansion

/-- Okun–Schreve, *Orders and fibering*, Claim in the proof of Theorem
7.1. Only the specified finite family, both signs of the same integral
character, and the subgroup terms from their proof are needed. -/
def OkunSchreve : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (C : RFRS G) (p : ℕ) [Fact p.Prime]
    (D : Type) [DivisionRing D] (r : Realization p G D), r.Linnell →
    ∀ (J : Type) [Finite J] (b : J → D), ∃ (n : ℕ) (ξ : C.H n →* Multiplicative ℤ),
      ∀ s : Section (C.H n), (∃ E : Expansion r ξ, E.Admits s b) ∧
        (∃ E : Expansion r ξ⁻¹, E.Admits s b)

theorem matrix_restriction (os : OkunSchreve) (G : Type) [Group G] [Group.FG G] (C : RFRS G)
    (p : ℕ) [Fact p.Prime] (D : Type) [DivisionRing D] (r : Realization p G D)
    (hl : r.Linnell) (I : Type) [Fintype I] [DecidableEq I] (A : Block p G I)
    (h : IsUnit (r.matrix A)) : ∃ (n : ℕ) (ξ : C.H n →* Multiplicative ℤ),
      ∀ s : Section (C.H n), InverseRows A s ξ ∧ InverseRows A s ξ⁻¹ := by
  obtain ⟨u,hu⟩ := h
  let B : Matrix I I D := ↑u⁻¹
  have hb : B * r.matrix A = 1 := by rw [← hu]; exact u.inv_val
  obtain ⟨n,ξ,e⟩ := os G C p D r hl (I × I) (fun w => B w.1 w.2)
  refine ⟨n,ξ,fun s => ?_⟩
  obtain ⟨⟨P,hp⟩,⟨N,hn⟩⟩ := e s
  exact ⟨P.inverse_rows s hl A B hb hp,N.inverse_rows s hl A B hb hn⟩

end TwoLink.Algebra.Published
