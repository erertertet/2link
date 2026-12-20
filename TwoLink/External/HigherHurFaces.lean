module

public import TwoLink.External.HigherHurAlternating
public import TwoLink.External.HurHorn

/-!
# The table of singular faces

The entries of our table are singular simplices with constant boundary.
Duplicating a vertex realizes two adjacent equal entries. The two horn
conditions use the explicit retraction of a simplex onto a horn.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Convexity Singular Hur

variable {X : Type} [TopologicalSpace X] {n : ℕ} {y : X}

def Based (n : ℕ) (y : X) :=
  {σ : Simplex (n+1) X // ∀ i, face σ i = ContinuousMap.const _ y}

namespace Based

instance : Zero (Based n y) := ⟨⟨ContinuousMap.const _ y,fun _ => rfl⟩⟩

def simplex (a : Based n y) : Simplex (n+1) X := a.val

theorem on_face (a : Based n y) (i : Fin (n+2)) :
    face a.simplex i = ContinuousMap.const _ y := a.property i

theorem on_boundary (a : Based n y) (x : Delta (n+1)) (i : Fin (n+2))
    (h : x.weights i = 0) : a.simplex x = y := by
  obtain ⟨z,rfl⟩ := (incl_zero_iff i x).mp h
  exact DFunLike.congr_fun (a.on_face i) z

theorem ext {a b : Based n y} (h : a.simplex = b.simplex) : a = b := Subtype.ext h

private theorem pred_id {k : Fin (n+2)} {j : Fin (n+3)}
    (h : j = k.castSucc ∨ j = k.succ) :
    k.predAbove ∘ j.succAbove = id := by
  funext i
  rcases h with rfl|rfl
  · exact Fin.predAbove_succAbove k i
  · exact Fin.succAbove_right_injective
      (Fin.succ_succAbove_predAbove (Fin.succAbove_ne k.succ i))

private theorem pred_miss {k : Fin (n+2)} {j : Fin (n+3)}
    (h : ¬(j = k.castSucc ∨ j = k.succ)) :
    k.predAbove j ∉ Set.range (k.predAbove ∘ j.succAbove) := by
  rintro ⟨i,he⟩
  change k.predAbove (j.succAbove i) = _ at he
  apply Fin.succAbove_ne j i
  by_cases h' : j.succAbove i = k.castSucc
  · have hn : j.succAbove i ≠ k.succ := by rw [h']; exact Fin.castSucc_lt_succ.ne
    rw [← Fin.succ_succAbove_predAbove hn,he,Fin.succ_succAbove_predAbove (not_or.mp h).2]
  · rw [← Fin.succAbove_predAbove h',he,Fin.succAbove_predAbove (not_or.mp h).1]

def duplicate (a : Based n y) (k : Fin (n+2)) : Simplex (n+2) X :=
  a.simplex.comp ⟨_,StdSimplex.continuous_map ℝ k.predAbove⟩

theorem duplicate_face (a : Based n y) (k : Fin (n+2)) (j : Fin (n+3)) :
    face (a.duplicate k) j =
      (if j.val = k.val ∨ j.val = k.val+1 then a else 0).simplex := by
  apply ContinuousMap.ext
  intro x
  change a.simplex (StdSimplex.map k.predAbove (StdSimplex.map j.succAbove x)) = _
  rw [← StdSimplex.map_comp]
  by_cases h : j = k.castSucc ∨ j = k.succ
  · rw [pred_id h,StdSimplex.map_id,ite_eq_left (show j.val = k.val ∨ j.val = k.val+1 from
      h.imp (congrArg Fin.val) (congrArg Fin.val))]
  · rw [ite_eq_right (fun e => h (e.imp Fin.ext Fin.ext))]
    exact a.on_boundary _ (k.predAbove j)
      ((StdSimplex.mem_range_map_iff _ _).mp ⟨x,rfl⟩ _ (pred_miss h))

def realizable (D : Fin (n+3) → Based n y) : Prop :=
  ∃ σ : Simplex (n+2) X, ∀ j, face σ j = (D j).simplex

theorem fill (l : Fin (n+3)) (D : Fin (n+3) → Based n y) :
    ∃ a, realizable (Function.update D l a) := by
  have hc : Horn.Compatible l (fun i => (D i).simplex) := by
    intro i j _ _
    rw [on_face,on_face]
  obtain ⟨σ,hσ⟩ := Horn.fill hc
  let a : Based n y := ⟨face σ l,fun j => by
    rw [← face_face,hσ _ (Fin.succAbove_ne _ _),on_face]⟩
  refine ⟨a,σ,fun i => ?_⟩
  by_cases h : i = l
  · subst i
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne h]
    exact hσ i h

theorem horn (M : Fin (n+4) → Fin (n+4) → Based n y)
    (hs : ∀ i j, M i j = M j i) (l : Fin (n+4))
    (h : ∀ i, i ≠ l → realizable (row M i)) : realizable (row M l) := by
  classical
  have he (i) : ∃ σ : Simplex (n+2) X, i ≠ l → ∀ j, face σ j = (row M i j).simplex := by
    by_cases hi : i = l
    · exact ⟨ContinuousMap.const _ y,fun e => (e hi).elim⟩
    · obtain ⟨σ,hσ⟩ := h i hi
      exact ⟨σ,fun _ => hσ⟩
  choose σ hσ using he
  have hc : Horn.Compatible l σ := by
    intro i j hi hj
    rw [hσ _ hj,hσ _ hi,row,row,Fin.succAbove_succAbove_predAbove,hs]
  obtain ⟨τ,hτ⟩ := Horn.fill hc
  refine ⟨face τ l,fun j => ?_⟩
  rw [← face_face,hτ _ (Fin.succAbove_ne _ _),hσ _ (Fin.succAbove_ne _ _),row,row,
    Fin.succAbove_succAbove_predAbove,hs]

def table (n : ℕ) (y : X) : Table (Based n y) (n+3) where
  rel := realizable
  flat := ⟨ContinuousMap.const _ y,fun _ => rfl⟩
  dup k hk a := ⟨a.duplicate ⟨k,by omega⟩,a.duplicate_face _⟩
  fill := fill
  horn := horn

end Based
end TwoLink.External.HigherHur
