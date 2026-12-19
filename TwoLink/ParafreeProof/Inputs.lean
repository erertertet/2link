module

public import TwoLink.ParafreeProof.Restriction

/-!
# Invertibility from augmentation

Combine universal matrix rank with the finite simultaneous expansion
theorem. No group-theoretic or topological conclusion of the 2026
preprint is assumed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra
namespace Published

open Fox

variable {p : ℕ} {G I : Type} [Group G]
variable [Fact p.Prime]

def augmentation (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Realization p G (ZMod p) :=
  ⟨RingHom.id _,1,fun _ _ => Commute.one_right _⟩

lemma augmentation_eq [DecidableEq I] {A : Block p G I} (h : Augmented A) :
    (augmentation p G).matrix A = 1 := by
  ext i j
  have he := h i (fun a => if a = j then 1 else 0)
  rw [Matrix.one_apply]
  simpa only [Realization.matrix,Matrix.of_apply,augmentation,RingHom.id_apply,
    MonoidHom.one_apply,mul_one,pair,mul_ite,mul_zero] using he

theorem restriction [Group.FG G] [Finite I] (jz : JaikinZapirain) (os : OkunSchreve)
    (C : RFRS G) {A : Block p G I} (h : Augmented A) :
    ∃ (n : ℕ) (ξ : C.H n →* Multiplicative ℤ),
      ∀ s : Section (C.H n), InverseRows A s ξ ∧ InverseRows A s ξ⁻¹ := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨L,_,r,hl,hu⟩ := jz G C p
  have inv : IsUnit ((augmentation p G).matrix A) := by rw [augmentation_eq h]; exact isUnit_one
  exact matrix_restriction os G C p L r hl I A (hu I A _ _ inv)

end Published
end TwoLink.Algebra
