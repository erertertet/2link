module

public import TwoLink.External.HurSphere
public import TwoLink.External.HurEdges

/-!
# The cocycle of a labelled tetrahedron

After quotienting chains by spherical cycles, the score of a triangle
depends only on its three edges. To see this, glue the same extra faces
to both triangles and use a horn filler. Three successive replacements
move all vertices to the chosen basepoint and collapse all the edges.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular

variable {Y : Type} [TopologicalSpace Y] {y : Y}
variable {a b c d u v : Simplex 2 Y}

theorem score_folded (h₀ : face u 0 = ContinuousMap.const _ y)
    (h : face u 1 = face u 2) : score y u = score y (ContinuousMap.const _ y) := by
  obtain ⟨σ,h₁,h₂,h₃,ha₀,ha₁,ha₂⟩ := fill₀ (b := u) (c := u) (d := u) rfl h.symm rfl
  have ha : Collapsed y (face σ 0) :=
    .mk (ha₀.trans h₀) (ha₁.trans h₀) (ha₂.trans h₀)
  have hs := score_tetra y σ
  rw [h₁,h₂,h₃,score_collapsed ha,sub_add_cancel,sub_eq_zero] at hs
  exact hs.symm

theorem score_last (h₀ : face u 0 = face v 0) (h₁ : face u 1 = face v 1)
    (h₂ : face u 2 = face v 2) (he : face u 0 (.single 1) = y) :
    score y u = score y v := by
  let t := repeatLast (face u 0)
  have ht₀ : face t 0 = ContinuousMap.const _ y := by rw [← he]; exact repeatLast₀ _
  have ht₁ : face t 1 = face u 0 := repeatLast₁ _
  have ht₂ : face t 2 = face u 0 := repeatLast₂ _
  obtain ⟨σ,ha,hc,hd,hb₀,hb₁,hb₂⟩ := fill₁ ht₁ (ht₂.trans h₀) h₂
  have hs := score_tetra y σ
  rw [ha,hc,hd,score_folded ht₀ (ht₁.trans ht₂.symm),
    score_folded (hb₀.trans ht₀) (hb₁.trans (h₁.trans hb₂.symm)),
    sub_self,zero_add,sub_eq_zero] at hs
  exact hs

variable [PathConnectedSpace Y]

theorem score_same (y : Y) (h₀ : face u 0 = face v 0) (h₁ : face u 1 = face v 1)
    (h₂ : face u 2 = face v 2) : score y u = score y v := by
  obtain ⟨x₀,x₁,x₂,p,q,r,hp,hq,_,_⟩ := read u
  let e := edge (PathConnectedSpace.somePath x₂ y)
  obtain ⟨a,ha₀,ha₂⟩ := triangle (p := face u 0) (q := e) (by simp [e,hq])
  obtain ⟨c,hc₀,hc₂⟩ := triangle (p := face u 2) (q := face a 1) (by
    have hh : face (face a 1) 1 = face (face a 2) 1 := (face_face a 1 1).symm
    rw [hh,ha₂,hq,hp]
    simp)
  obtain ⟨s,hs₀,hs₂,hs₃,hu₀,hu₁,hu₂⟩ := fill₁ hc₀.symm ha₂ hc₂
  obtain ⟨t,ht₀,ht₂,ht₃,hv₀,hv₁,hv₂⟩ :=
    fill₁ hc₀.symm (ha₂.trans h₀) (hc₂.trans h₂)
  have he : face (face s 1) 0 (.single 1) = y := by
    rw [hu₀,ha₀]
    exact edge_one _
  have heq := score_last (hu₀.trans hv₀.symm) (hu₁.trans hv₁.symm)
    (hu₂.trans (h₁.trans hv₂.symm)) he
  have l := score_tetra y s
  have r' := score_tetra y t
  rw [hs₀,hs₂,hs₃,heq,sub_eq_zero] at l
  rw [ht₀,ht₂,ht₃,sub_eq_zero] at r'
  exact l.symm.trans r'

/-- Only matching labels on the edges are required. No extension of the
prescribed boundary to the tetrahedron is assumed. -/
theorem score_boundary (y : Y) (hab : face a 0 = face b 0) (hac : face a 1 = face c 0)
    (had : face a 2 = face d 0) (hbc : face b 1 = face c 1) (hbd : face b 2 = face d 1)
    (hcd : face c 2 = face d 2) :
    score y a - score y b + score y c - score y d = 0 := by
  obtain ⟨σ,h₁,h₂,h₃,ha₀,ha₁,ha₂⟩ := fill₀ hbc hbd hcd
  have hs := score_tetra y σ
  rwa [h₁,h₂,h₃,score_same y (ha₀.trans hab.symm) (ha₁.trans hac.symm)
    (ha₂.trans had.symm)] at hs

end TwoLink.External.Hur
