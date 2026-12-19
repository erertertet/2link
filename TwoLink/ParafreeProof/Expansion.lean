module

public import TwoLink.ParafreeProof.Linnell

/-!
# Restriction of scalars in an integral direction

We use the Claim in Okun–Schreve, *Orders and fibering*, proof of
Theorem 7.1, for finitely many division-ring elements. We only retain
the additive coefficients of the Novikov series and their behaviour
under right multiplication by a monomial of the subgroup ring.

Everything about the passage from the subgroup to the regular basis of
the entire group is proved here. In particular the indexing convention
is that h s(a) has coefficient indexed by (h,a), not by (a,h).
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published

open scoped Classical
open Gradient Fox

variable {p : ℕ} {G D J : Type} [Group G] [DivisionRing D]
  {H : Subgroup G} [H.Normal] {ξ : H →* Multiplicative ℤ}
  {r : Realization p G D}

/-- The part of a subring of D_H which admits simultaneous Novikov
expansions in one direction. We take coefficients in the convention
"finite above each cutoff", i.e. the Novikov ring for -ξ. -/
structure Expansion (r : Realization p G D) {H : Subgroup G} (ξ : H →* Multiplicative ℤ) where
  L : Subring D
  inside : ∀ b : L, (b : D) ∈ r.divClosure H
  contains : ∀ c (h : H), r.k c * r.ρ h ∈ L
  valAt : H → L →+ ZMod p
  unit : ∀ h, valAt h 1 = if h = 1 then 1 else 0
  shift : ∀ h (b : L) c (g : H),
    valAt h (b * ⟨_,contains c g⟩) = valAt (h*g⁻¹) b * c
  finite : ∀ (b : L) (m : ℤ), {h | valAt h b ≠ 0 ∧ m ≤ ht ξ h}.Finite

namespace Expansion

variable (E : Expansion r ξ) (s : Section H)

abbrev Row := (G ⧸ H) → E.L

def atom (c : ZMod p) (g : H) : E.L := ⟨_,E.contains c g⟩

omit [H.Normal] in
@[simp] lemma coe_atom (c : ZMod p) (g : H) :
    (E.atom c g : D) = r.k c * r.ρ g := rfl

omit [H.Normal] in
lemma val_atom (h g : H) (c : ZMod p) :
    E.valAt h (E.atom c g) = if h = g then c else 0 := by
  have eq := E.shift h 1 c g
  simpa only [atom,one_mul,E.unit,mul_inv_eq_one,ite_mul,zero_mul] using eq

/-- Read a regular coefficient from the corresponding coset. -/
def read (v : G) : E.Row →+ ZMod p where
  toFun f := E.valAt (s.part v) (f (QuotientGroup.mk' H v))
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma read_finite [H.FiniteIndex] (f : E.Row) (m : ℤ) :
    {v | E.read s v f ≠ 0 ∧ m ≤ ht ξ (s.part v)}.Finite := by
  apply (Set.finite_iUnion (fun a : G ⧸ H => (E.finite (f a) m).image
    (fun h : H => (h : G) * s.rep a))).subset
  intro v hv
  exact Set.mem_iUnion.mpr ⟨QuotientGroup.mk' H v,s.part v,hv,s.part_reverse v⟩

/-- A basis vector in coset coordinates. -/
def basis (u : G) : E.Row :=
  fun a => if a = QuotientGroup.mk' H u then E.atom 1 (s.part u) else 0

lemma read_basis (u v : G) :
    E.read s v (E.basis s u) = if v = u then 1 else 0 := by
  change E.valAt (s.part v) (E.basis s u (QuotientGroup.mk' H v)) = _
  by_cases hv : v = u
  · subst v
    simp [basis,E.val_atom]
  rw [ite_eq_right hv]
  unfold basis
  split
  · rename_i he
    have hne : s.part v ≠ s.part u := fun e =>
      hv (s.coordinates.injective (Prod.ext e he))
    rw [E.val_atom,ite_eq_right hne]
  · exact map_zero _

/-- Right multiplication by c*g permutes the cosets and makes a jump in H. -/
def move (f : E.Row) (c : ZMod p) (g : G) : E.Row :=
  fun b =>
    let a := b * (QuotientGroup.mk' H g)⁻¹
    f a * E.atom c (s.jump a g)

lemma read_move (v : G) (f : E.Row) (c : ZMod p) (g : G) :
    E.read s v (E.move s f c g) = E.read s (v*g⁻¹) f * c := by
  have he : s.part v * (s.jump (QuotientGroup.mk' H (v*g⁻¹)) g)⁻¹ = s.part (v*g⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul,← s.part_mul,inv_mul_cancel_right]
  rw [map_mul,map_inv] at he
  simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,move,atom,E.shift,he,map_mul,map_inv]

variable [Fintype (G ⧸ H)]

/-- Coordinates in D with respect to the section. -/
def evaluate : E.Row →+ D where
  toFun f := ∑ a, (f a : D) * r.ρ (s.rep a)
  map_zero' := by simp
  map_add' f g := by simp [add_mul,Finset.sum_add_distrib]

lemma evaluate_injective (hl : r.Linnell) : Function.Injective (E.evaluate s) := by
  have ker (f : E.Row) (hf : E.evaluate s f = 0) : f = 0 := by
    let e := (Fintype.equivFin (G ⧸ H)).symm
    have hd (i j : Fin (Fintype.card (G ⧸ H)))
        (h : s.rep (e i) * (s.rep (e j))⁻¹ ∈ H) : i = j := by
      have he : QuotientGroup.mk' H _ = 1 := (QuotientGroup.eq_one_iff _).mpr h
      rw [map_mul,map_inv,s.right,s.right,mul_inv_eq_one] at he
      exact e.injective he
    have hz := hl.independent H _ (fun i => s.rep (e i)) (fun i => (f (e i) : D))
      hd (fun i => E.inside _) ((e.sum_comp (fun a => (f a : D) * r.ρ (s.rep a))).trans hf)
    funext a
    obtain ⟨i,rfl⟩ := e.surjective a
    exact Subtype.ext (hz i)
  intro f g e
  exact sub_eq_zero.mp (ker (f-g) (by rw [map_sub,e,sub_self]))

lemma evaluate_basis (u : G) : E.evaluate s (E.basis s u) = r.ρ u := by
  change (∑ a, (E.basis s u a : D) * r.ρ (s.rep a)) = _
  rw [Finset.sum_eq_single (QuotientGroup.mk' H u)]
  · simp only [basis,ite_true,coe_atom,map_one,one_mul,← map_mul,s.part_reverse]
  · intro b _ h
    simp only [basis,ite_eq_right h,Subring.coe_zero,zero_mul]
  · simp

lemma evaluate_move (f : E.Row) (c : ZMod p) (g : G) :
    E.evaluate s (E.move s f c g) = E.evaluate s f * (r.k c * r.ρ g) := by
  change (∑ b, (E.move s f c g b : D) * r.ρ (s.rep b)) =
    (∑ a, (f a : D) * r.ρ (s.rep a)) * _
  rw [Finset.sum_mul,← Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk' H g))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hg : (s.jump a g : G) * s.rep (a * QuotientGroup.mk' H g) = s.rep a * g := by
    simpa only [map_mul,s.right,Section.jump] using s.part_reverse (s.rep a * g)
  simp only [move,Equiv.coe_mulRight,mul_inv_cancel_right,Subring.coe_mul,coe_atom]
  simp only [mul_assoc]
  rw [← map_mul,hg,map_mul,← mul_assoc (r.k c),(r.commute _ _).eq,mul_assoc]

end Expansion
end TwoLink.Algebra.Published
