module

public import TwoLink.ParafreeProof.Nielsen
public import TwoLink.ParafreeProof.Build
public import TwoLink.ParafreeProof.Schreier

/-!
# Normalizing the generating tuple after the choice of character
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

open Gradient

variable {W F Y : Type} [Group W] [Group F] {p : ℕ} [Fact p.Prime]
  [Finite Y] {j : F →* W} {χ : W →* Multiplicative ℤ} {z : Y → W}

/-- Lift a finite basis of F along j, then replace each extra letter z by
z t^{-χ(z)}. Both one-sided conditions survive the replacement. -/
theorem normalize_frame [IsFreeGroup F] [Group.FG F]
    (cmp : PComparison p j) (sep : ResiduallyP p W)
    (gen : ∀ B : Subgroup W, j.range ≤ B → (∀ i, z i ∈ B) → B = ⊤)
    (unit : ∃ g : F, χ (j g) = .ofAdd 1)
    (hl : OneSide p χ j.range z) (hr : OneSide p χ⁻¹ j.range z) :
    ∃ (X : Type) (_ : Finite X) (D : Frame W X Y) (d : ℕ), D.Controlled p d := by
  obtain ⟨g,hg⟩ := unit
  obtain ⟨X,_,v,hv,ht₁,hx⟩ := Nielsen.basis (χ := χ.comp j) (u := g) hg
  let t := j (v none)
  have ht₁' : χ t = .ofAdd 1 := ht₁
  let x (a : X) : χ.ker := ⟨j (v (some a)),hx a⟩
  let y (i : Y) : χ.ker := ⟨z i * t^(-ht χ (z i)),by
    rw [MonoidHom.mem_ker,map_mul,Cyclic.height_pow ht₁']
    exact Multiplicative.toAdd.injective (by simp [ht])⟩
  have span (B : Subgroup W) (hB : ∀ i, j (v i) ∈ B) : j.range ≤ B := by
    have eq := all_of_basis hv.2 (B.comap j) hB
    rintro _ ⟨a,rfl⟩
    exact show a ∈ B.comap j by rw [eq]; trivial
  let D : Frame W X Y := {
    χ := χ
    t := t
    ht₁ := ht₁'
    x := x
    y := y
    gen := by
      intro B hT hX hY
      apply gen B (span B (by rintro (_|a); exact hT; exact hX a))
      intro i
      exact (B.mul_mem_cancel_right (B.zpow_mem hT (-ht χ (z i)))).mp (hY i)
  }
  have he (i : Option X) : D.first i = j (v i) := by cases i <;> rfl
  have ej : FreeGroup.lift D.first = j.comp (FreeGroup.lift v) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of,he]
  have hp : PComparison p (FreeGroup.lift D.first) := by
    rw [ej]
    exact cmp.reindex _ hv
  have ex (i : Y) : (z i)⁻¹ * D.extra i ∈ j.range := by
    change (z i)⁻¹ * (z i * t^(-ht χ (z i))) ∈ _
    rw [inv_mul_cancel_left]
    exact j.range.zpow_mem ⟨_,rfl⟩ _
  obtain ⟨d,h₁,h₂⟩ := (hl.change_extra ex).both (x := D.first) (hr.change_extra ex)
    (fun B hB => span B (fun i => he i ▸ hB i))
  exact ⟨X,inferInstance,D,d,hp,sep,h₁,h₂⟩

end TwoLink.Algebra
