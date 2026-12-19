module

public import TwoLink.ParafreeProof.Fox

/-!
# Coset coordinates for restriction of a finite matrix
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

structure Section {G : Type} [Group G] (H : Subgroup G) [H.Normal] where
  rep : G ⧸ H → G
  right : ∀ a, QuotientGroup.mk' H (rep a) = a

namespace Section

variable {G I : Type} [Group G] {H : Subgroup G} [H.Normal] (s : Section H)

def part (g : G) : H := ⟨g * (s.rep (QuotientGroup.mk' H g))⁻¹,by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H _ = 1
  rw [map_mul,map_inv,s.right,mul_inv_cancel]⟩

def jump (a : G ⧸ H) (g : G) : H := s.part (s.rep a * g)

@[simp] lemma part_rep (a : G ⧸ H) : s.part (s.rep a) = 1 := by
  apply Subtype.ext
  simp only [part,s.right,mul_inv_cancel,Subgroup.coe_one]

lemma part_mul (g k : G) :
    s.part (g*k) = s.part g * s.jump (QuotientGroup.mk' H g) k := by
  apply Subtype.ext
  simp only [jump,part,map_mul,s.right,Subgroup.coe_mul]
  group

lemma part_subgroup (h : H) (g : G) : s.part (h*g) = h * s.part g := by
  have hh : QuotientGroup.mk' H h = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  apply Subtype.ext
  simp only [part,map_mul,hh,one_mul,Subgroup.coe_mul,mul_assoc]

@[simp] lemma part_normal (h : H) (a : G ⧸ H) : s.part (h*s.rep a) = h := by
  rw [part_subgroup,part_rep,mul_one]

lemma part_reverse (g : G) :
    (s.part g : G) * s.rep (QuotientGroup.mk' H g) = g := inv_mul_cancel_right _ _

/-- Restricting scalars is just this reindexing of the regular basis. -/
def coordinates : G ≃ H × (G ⧸ H) where
  toFun g := (s.part g,QuotientGroup.mk' _ g)
  invFun v := (v.1 : G) * s.rep v.2
  left_inv := s.part_reverse
  right_inv v := Prod.ext (s.part_normal _ _) (by
    dsimp only
    rw [map_mul,s.right,show QuotientGroup.mk' H v.1 = 1 from
      (QuotientGroup.eq_one_iff _).mpr v.1.property,one_mul])

open Gradient

def height (ξ : H →* Multiplicative ℤ) (v : G × I) : ℤ := ht ξ (s.part v.1)

lemma displacement (ξ : H →* Multiplicative ℤ) (u v : G × I) :
    s.height ξ v = s.height ξ u +
      ht ξ (s.jump (QuotientGroup.mk' H u.1) (u.1⁻¹*v.1)) := by
  have he := s.part_mul u.1 (u.1⁻¹*v.1)
  rw [mul_inv_cancel_left] at he
  simp only [height,he,ht_mul]

end Section
end TwoLink.Algebra
