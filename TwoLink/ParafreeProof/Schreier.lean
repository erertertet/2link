module

public import TwoLink.ParafreeProof.Local

/-!
# Restriction to a cover by the Schreier rule

The section lies entirely in the image of the free group on x.
For functions whose periods contain the lifted x-subgroup, pulling
back along Section.part kills all x-edges. The increments on y-edges
are exactly the increments on the Schreier generators. This verifies
the restricted Fox equations without choosing spellings on a new basis.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

open Gradient Fox

variable {G F X Y : Type} [Group G] [Group F] {H : Subgroup G} [H.Normal]
  {j : F →* G} {p : ℕ}

structure Inside (j : F →* G) (H : Subgroup G) [H.Normal] extends Section H where
  inside : ∀ a, rep a ∈ j.range

namespace Inside

theorem exists_of_comparison [Fact p.Prime] (cmp : PComparison p j)
    {r : ℕ} (hh : H.index = p^r) : Nonempty (Inside j H) := by
  have : H.FiniteIndex := ⟨hh ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have onto := cmp.onto (IsPGroup.of_card (n := r) (G := G ⧸ H) hh)
    _ (QuotientGroup.mk'_surjective H)
  choose t ht using onto
  exact ⟨⟨⟨fun a => j (t a),ht⟩,fun _ => ⟨_,rfl⟩⟩⟩

variable (s : Inside j H)

def schreier (y : Y → G) (v : (G ⧸ H) × Y) := s.jump v.1 (y v.2)

lemma jump_mem {g : G} (hg : g ∈ j.range) (a : G ⧸ H) :
    s.jump a g ∈ (j.subgroupComap H).range := by
  have he : (s.jump a g : G) ∈ j.range :=
    j.range.mul_mem (j.range.mul_mem (s.inside a) hg) (j.range.inv_mem (s.inside _))
  obtain ⟨b,hb⟩ := he
  exact ⟨⟨b, (show j b ∈ H by rw [hb]; exact (s.jump a g).property)⟩,Subtype.ext hb⟩

lemma jump_mul (a : G ⧸ H) (u v : G) :
    s.jump a (u*v) = s.jump a u * s.jump (a * QuotientGroup.mk' H u) v := by
  change s.part (s.rep a * (u*v)) = s.part (s.rep a*u) * _
  rw [← mul_assoc,s.part_mul (s.rep a*u),map_mul,s.right]

@[simp] lemma jump_one (a : G ⧸ H) : s.jump a 1 = 1 := by
  unfold Section.jump
  rw [mul_one,s.part_rep]

def preserving (B : Subgroup H) : Subgroup G where
  carrier := {g | ∀ a, s.jump a g ∈ B}
  one_mem' := by intro a; rw [s.jump_one]; exact B.one_mem
  mul_mem' := by
    intro u v hu hv a
    rw [s.jump_mul]
    exact B.mul_mem (hu _) (hv _)
  inv_mem' := by
    intro u hu a
    have h := s.jump_mul a u⁻¹ u
    rw [inv_mul_cancel,s.jump_one] at h
    rw [eq_inv_of_mul_eq_one_left h.symm]
    exact B.inv_mem (hu _)

lemma generate {x : X → G} {y : Y → G} (sur : Function.Surjective (Fox.eval x y))
    (s : Inside (FreeGroup.lift x) H) (B : Subgroup H)
    (hf : (FreeGroup.lift x |>.subgroupComap H).range ≤ B)
    (hy : ∀ v, s.schreier y v ∈ B) : B = ⊤ := by
  have all (g : G) : g ∈ s.preserving B := by
    obtain ⟨w,rfl⟩ := sur g
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact (s.preserving B).one_mem
    | of k =>
      rcases k with i | i
      · rw [Fox.eval,FreeGroup.lift_apply_of,Sum.elim_inl]
        exact fun a => hf (s.jump_mem ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩ a)
      · rw [Fox.eval,FreeGroup.lift_apply_of,Sum.elim_inr]
        exact fun a => hy (a,i)
    | inv_of k ih => rw [map_inv]; exact (s.preserving B).inv_mem ih
    | mul v w ih ik => rw [map_mul]; exact (s.preserving B).mul_mem ih ik
  apply top_unique
  intro g _
  have he := all ((s.rep 1)⁻¹ * (g : G) * s.rep 1) 1
  change s.part (s.rep 1 * _) ∈ B at he
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,s.part_normal] at he
  exact he

theorem detect [Finite Y] [H.FiniteIndex] {x : X → G} {y : Y → G}
    {A : Block p G Y} (cyc : Cycles x y A)
    (s : Inside (FreeGroup.lift x) H) {ξ : H →* Multiplicative ℤ}
    (hi : InverseRows A s.toSection ξ) :
    OneSide p ξ ((FreeGroup.lift x).subgroupComap H).range (s.schreier y) := by
  intro f hf hy i
  let F (g : G) := f (s.part g)
  have hx (j : X) : x j ∈ periods F := by
    intro g
    unfold F
    rw [s.part_mul]
    exact hf (s.jump_mem ⟨FreeGroup.of j,FreeGroup.lift_apply_of⟩ _) _
  let a (v : G × Y) := delta F v.1 (y v.2)
  have he (g : G) (j : Y) : a (g,j) =
      delta f (s.part g) (s.schreier y (QuotientGroup.mk' H g,j)) := by
    simp only [a,delta,F,s.part_mul,schreier]
  have support (v : G × Y) (hv : s.height ξ v < 0) : a v = 0 :=
    (he _ _).trans (hy _ hv _)
  have kill (u : G × Y) :
      pair (A u.2) (fun b => a (u.1*b.1,b.2)) = 0 := cyc F hx _ _
  have eq := hi.detect a support kill (s.rep i.1,i.2)
  rw [he,s.part_rep,s.right] at eq
  exact eq

end Inside
end TwoLink.Algebra
