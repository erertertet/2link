module

public import TwoLink.External.HurLabels

/-!
# Comparing a triangle with its bar representative

Triangulate a prism into three tetrahedra. Its vertical edges are the
chosen paths from the basepoint to the vertices. The side terms are
the scores of the two triangles of each of the three edge squares.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular

variable {Y P : Type} [TopologicalSpace Y] [Group P]

theorem fill₂ {a b d : Simplex 2 Y} (hab : face a 0 = face b 0)
    (had : face a 2 = face d 0) (hbd : face b 2 = face d 1) :
    ∃ σ : Simplex 3 Y, face σ 0 = a ∧ face σ 1 = b ∧ face σ 3 = d ∧
      face (face σ 2) 0 = face a 1 ∧ face (face σ 2) 1 = face b 1 ∧
      face (face σ 2) 2 = face d 2 := by
  let D : Fin 4 → Simplex 2 Y := ![a,b,b,d]
  have ht : Horn.Compatible 2 D := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact hab
      | exact hab.symm
      | exact had
      | exact had.symm
      | exact hbd
      | exact hbd.symm
      | exact False.elim (hi rfl)
      | exact False.elim (hj rfl)
  obtain ⟨σ,hσ⟩ := Horn.fill ht
  have ha : face σ 0 = a := hσ 0 (by decide)
  have hb : face σ 1 = b := hσ 1 (by decide)
  have hd : face σ 3 = d := hσ 3 (by decide)
  exact ⟨σ,ha,hb,hd,(face_face σ 0 1).trans (congrArg (face · 1) ha),
    (face_face σ 1 1).trans (congrArg (face · 1) hb),
    (face_face σ 2 2).symm.trans (congrArg (face · 2) hd)⟩

variable [PathConnectedSpace Y] {y : Y} (E : FundamentalGroup Y y ≃* P)

theorem prism (σ : Simplex 2 Y) :
    score y σ = barScore E (label E (face σ 0)) (label E (face σ 2)) +
      (correction E (face σ 0) - correction E (face σ 1) + correction E (face σ 2)) := by
  let s := standard E (label E (face σ 0)) (label E (face σ 2))
  obtain ⟨a₀₂,a₀₀,a₀₁,b₀₂,b₀₀⟩ := square_faces E (face σ 0)
  obtain ⟨a₁₂,a₁₀,a₁₁,b₁₂,b₁₀⟩ := square_faces E (face σ 1)
  obtain ⟨a₂₂,a₂₀,a₂₁,b₂₂,b₂₀⟩ := square_faces E (face σ 2)
  have p : face (bottom E (face σ 1)) 2 = face (bottom E (face σ 2)) 2 := by
    rw [a₁₂,a₂₂,face_apply,face_apply,incl_single,incl_single]
    rfl
  have q : face (top E (face σ 0)) 0 = face (top E (face σ 1)) 0 := by
    rw [b₀₀,b₁₀,face_apply,face_apply,incl_single,incl_single]
    rfl
  have r : face (bottom E (face σ 0)) 2 = face (top E (face σ 2)) 0 := by
    rw [a₀₂,b₂₀,face_apply,face_apply,incl_single,incl_single]
    rfl
  have h₀ : face (top E (face σ 0)) 2 = face s 0 := b₀₂.trans (standard₀ _ _ _).symm
  have h₁ : face (top E (face σ 1)) 2 = face s 1 := by
    rw [b₁₂,label_mul]
    exact (standard₁ _ _ _).symm
  have h₂ : face (top E (face σ 2)) 2 = face s 2 := b₂₂.trans (standard₂ _ _ _).symm
  obtain ⟨t,ht₀,ht₂,ht₃,hm₀,hm₁,hm₂⟩ := fill₁ (a := σ) a₁₀.symm a₂₀.symm p
  obtain ⟨u,hu₀,hu₁,hu₃,hn₀,hn₁,hn₂⟩ := fill₂ q h₀ h₁
  have k := score_boundary y (a₀₀.trans hm₀.symm) (a₀₁.trans hn₀.symm) r
    (hm₁.trans (a₁₁.trans hn₁.symm)) (hm₂.trans a₂₁) (hn₂.trans h₂.symm)
  have l := score_tetra y t
  have m := score_tetra y u
  rw [ht₀,ht₂,ht₃] at l
  rw [hu₀,hu₁,hu₃] at m
  change score y σ = score y s + _
  unfold correction
  rw [← sub_eq_zero]
  convert show _ = (0 : Residue y) from (congrArg₂ (· + ·) (congrArg₂ (· - ·) l k) m).trans
    (by simp) using 1
  abel

end TwoLink.External.Hur
