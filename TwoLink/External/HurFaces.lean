module

public import TwoLink.External.HurHorn

/-!
# Low-dimensional face formulas for singular horns

Write the faces of the ordered tetrahedron ABCD as BCD, ACD, ABD, ABC.
The lemmas below fill the horn missing BCD or ACD, and record which
three edges bound the newly constructed face.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Convexity Singular

variable {Y : Type} [TopologicalSpace Y]

/-- The two-edge horn of a triangle. -/
theorem triangle {p q : Simplex 1 Y} (h : face q 1 = face p 0) :
    ∃ σ : Simplex 2 Y, face σ 0 = q ∧ face σ 2 = p := by
  let D : Fin 3 → Simplex 1 Y := ![q,q,p]
  have ht : Horn.Compatible 1 D := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact h
      | exact h.symm
      | exact False.elim (hi rfl)
      | exact False.elim (hj rfl)
  obtain ⟨σ,hσ⟩ := Horn.fill ht
  exact ⟨σ,hσ 0 (by decide),hσ 2 (by decide)⟩

variable {a b c d : Simplex 2 Y}

theorem fill₀ (hbc : face b 1 = face c 1) (hbd : face b 2 = face d 1)
    (hcd : face c 2 = face d 2) :
    ∃ σ : Simplex 3 Y, face σ 1 = b ∧ face σ 2 = c ∧ face σ 3 = d ∧
      face (face σ 0) 0 = face b 0 ∧ face (face σ 0) 1 = face c 0 ∧
      face (face σ 0) 2 = face d 0 := by
  let D : Fin 4 → Simplex 2 Y := ![b,b,c,d]
  have ht : Horn.Compatible 0 D := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact hbc
      | exact hbc.symm
      | exact hbd
      | exact hbd.symm
      | exact hcd
      | exact hcd.symm
      | exact False.elim (hi rfl)
      | exact False.elim (hj rfl)
  obtain ⟨σ,hσ⟩ := Horn.fill ht
  have hb : face σ 1 = b := hσ 1 (by decide)
  have hc : face σ 2 = c := hσ 2 (by decide)
  have hd : face σ 3 = d := hσ 3 (by decide)
  exact ⟨σ,hb,hc,hd, (face_face σ 0 0).symm.trans (congrArg (face · 0) hb),
    (face_face σ 0 1).symm.trans (congrArg (face · 0) hc),
    (face_face σ 0 2).symm.trans (congrArg (face · 0) hd)⟩

theorem fill₁ (hac : face a 1 = face c 0) (had : face a 2 = face d 0)
    (hcd : face c 2 = face d 2) :
    ∃ σ : Simplex 3 Y, face σ 0 = a ∧ face σ 2 = c ∧ face σ 3 = d ∧
      face (face σ 1) 0 = face a 0 ∧ face (face σ 1) 1 = face c 1 ∧
      face (face σ 1) 2 = face d 1 := by
  let D : Fin 4 → Simplex 2 Y := ![a,a,c,d]
  have ht : Horn.Compatible 1 D := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact hac
      | exact hac.symm
      | exact had
      | exact had.symm
      | exact hcd
      | exact hcd.symm
      | exact False.elim (hi rfl)
      | exact False.elim (hj rfl)
  obtain ⟨σ,hσ⟩ := Horn.fill ht
  have ha : face σ 0 = a := hσ 0 (by decide)
  have hc : face σ 2 = c := hσ 2 (by decide)
  have hd : face σ 3 = d := hσ 3 (by decide)
  exact ⟨σ,ha,hc,hd,(face_face σ 0 0).trans (congrArg (face · 0) ha),
    (face_face σ 1 1).symm.trans (congrArg (face · 1) hc),
    (face_face σ 1 2).symm.trans (congrArg (face · 1) hd)⟩

/-- Repeat the terminal vertex of an edge. -/
def repeatLast (p : Simplex 1 Y) : Simplex 2 Y :=
  p.comp ⟨_, StdSimplex.continuous_map ℝ (![0,1,1] : Fin 3 → Fin 2)⟩

@[simp] theorem repeatLast₀ (p : Simplex 1 Y) :
    face (repeatLast p) 0 = ContinuousMap.const _ (p (.single 1)) := by
  ext x
  change p ((x.map _).map _) = _
  rw [← StdSimplex.map_comp]
  have h : (![0,1,1] : Fin 3 → Fin 2) ∘ (0 : Fin 3).succAbove = fun _ => 1 := by decide
  rw [h,StdSimplex.map_const]
  rfl

@[simp] theorem repeatLast₁ (p : Simplex 1 Y) : face (repeatLast p) 1 = p := by
  ext x
  change p ((x.map _).map _) = _
  rw [← StdSimplex.map_comp]
  have h : (![0,1,1] : Fin 3 → Fin 2) ∘ (1 : Fin 3).succAbove = id := by decide
  rw [h,StdSimplex.map_id]

@[simp] theorem repeatLast₂ (p : Simplex 1 Y) : face (repeatLast p) 2 = p := by
  ext x
  change p ((x.map _).map _) = _
  rw [← StdSimplex.map_comp]
  have h : (![0,1,1] : Fin 3 → Fin 2) ∘ (2 : Fin 3).succAbove = id := by decide
  rw [h,StdSimplex.map_id]

end TwoLink.External.Hur
