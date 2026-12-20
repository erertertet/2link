module

public import TwoLink.External.HurSweep
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Three edges of a singular triangle

Three prescribed paths bound an ordered singular triangle precisely
when the concatenation of the first two is homotopic to the third
relative to the endpoints.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Convexity Singular
open scoped unitInterval

variable {Y : Type} [TopologicalSpace Y] {x y z : Y}

def edge (p : Path x y) : Simplex 1 Y :=
  p.toContinuousMap.comp StdSimplex.homeomorphI.toContinuousMap

@[simp] theorem edge_zero (p : Path x y) : edge p (.single 0) = x := by
  change p (StdSimplex.homeomorphI (.single 0)) = _
  rw [StdSimplex.homeomorphI_single_zero,Path.source]
@[simp] theorem edge_one (p : Path x y) : edge p (.single 1) = y := by
  change p (StdSimplex.homeomorphI (.single 1)) = _
  rw [StdSimplex.homeomorphI_single_one,Path.target]

@[simp] theorem edge_interval (p : Path x y) (t : I) :
    edge p (StdSimplex.homeomorphI.symm t) = p t := by simp [edge]

def along (e : Simplex 1 Y) : Path (e (.single 0)) (e (.single 1)) :=
  ⟨e.comp StdSimplex.homeomorphI.symm.toContinuousMap,by simp,by simp⟩

@[simp] theorem edge_along (e : Simplex 1 Y) : edge (along e) = e := by
  ext
  simp [edge,along]

@[simp] theorem face_edge_zero (p : Path x y) :
    face (edge p) 0 = ContinuousMap.const _ y := by
  ext u
  rw [Subsingleton.elim u (.single 0),face_apply,incl_single]
  exact edge_one p

@[simp] theorem face_edge_one (p : Path x y) :
    face (edge p) 1 = ContinuousMap.const _ x := by
  ext u
  rw [Subsingleton.elim u (.single 0),face_apply,incl_single]
  exact edge_zero p

/-- Recovering the labelled paths and a homotopy from a triangle. -/
theorem read (τ : Simplex 2 Y) :
    ∃ (a b c : Y) (p : Path a b) (q : Path b c) (r : Path a c),
      face τ 2 = edge p ∧ face τ 0 = edge q ∧ face τ 1 = edge r ∧
      (p.trans q).Homotopic r := by
  let a := τ (.single 0)
  let b := τ (.single 1)
  let c := τ (.single 2)
  let p : Path a b := (along (face τ 2)).cast (by
    rw [face_apply,incl_single]; rfl) (by rw [face_apply,incl_single]; rfl)
  let q : Path b c := (along (face τ 0)).cast (by
    rw [face_apply,incl_single]; rfl) (by rw [face_apply,incl_single]; rfl)
  let r : Path a c := (along (face τ 1)).cast (by
    rw [face_apply,incl_single]; rfl) (by rw [face_apply,incl_single]; rfl)
  refine ⟨a,b,c,p,q,r,(edge_along _).symm,(edge_along _).symm,(edge_along _).symm,
    ⟨{ toFun := fun u => τ (Sweep.sweep u)
       continuous_toFun := τ.continuous.comp Sweep.sweep.continuous
       map_zero_left := ?_
       map_one_left := ?_
       prop' := ?_ }⟩⟩
  · intro t
    change τ _ = (p.trans q) t
    rw [Path.trans_apply]
    split_ifs with ht
    · rw [Sweep.start_left t ⟨_,_⟩ ht rfl]
      rfl
    · rw [Sweep.start_right t ⟨_,_⟩ (le_of_not_ge ht) rfl]
      rfl
  · intro t
    rw [Sweep.finish]
    rfl
  · intro s t ht
    rcases ht with rfl | ht
    · change τ (Sweep.sweep (s,0)) = (p.trans q) 0
      rw [Sweep.left,Sweep.finish,StdSimplex.homeomorphI_symm_zero,incl_single,Path.source]
      rfl
    · obtain rfl : t = 1 := ht
      change τ (Sweep.sweep (s,1)) = (p.trans q) 1
      rw [Sweep.right,Sweep.finish,StdSimplex.homeomorphI_symm_one,incl_single,Path.target]
      rfl

private def firstHalf (t : I) : I :=
  ⟨t.val / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private def lastHalf (t : I) : I :=
  ⟨(1 + t.val) / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem realize {p : Path x y} {q : Path y z} {r : Path x z}
    (h : (p.trans q).Homotopic r) :
    ∃ τ : Simplex 2 Y, face τ 2 = edge p ∧ face τ 0 = edge q ∧ face τ 1 = edge r := by
  obtain ⟨H⟩ := h
  have hf := Sweep.factors H (fun s t => (H.source s).trans (H.source t).symm)
    (fun s t => (H.target s).trans (H.target t).symm)
  let τ := Sweep.quotient.lift H.toHomotopy.toContinuousMap hf
  have hs (s t : I) : τ (Sweep.sweep (s,t)) = H (s,t) :=
    DFunLike.congr_fun (Sweep.quotient.lift_comp H.toHomotopy.toContinuousMap hf) (s,t)
  refine ⟨τ,?_,?_,?_⟩
  · ext u
    obtain ⟨t,rfl⟩ := StdSimplex.homeomorphI.symm.surjective u
    have ht : (firstHalf t).val ≤ 1/2 := by unfold firstHalf; dsimp; linarith [t.property.2]
    rw [face_apply,edge_interval,← Sweep.start_left (firstHalf t) t ht
      (by unfold firstHalf; dsimp; ring),hs,H.apply_zero]
    change (p.trans q) _ = _
    rw [Path.trans_apply,dite_eq_left ht]
    apply congrArg (fun u => p u)
    ext
    simp only [firstHalf]
    ring
  · ext u
    obtain ⟨t,rfl⟩ := StdSimplex.homeomorphI.symm.surjective u
    have ht : 1/2 ≤ (lastHalf t).val := by unfold lastHalf; dsimp; linarith [t.property.1]
    rw [face_apply,edge_interval,← Sweep.start_right (lastHalf t) t ht
      (by unfold lastHalf; dsimp; ring),hs,H.apply_zero]
    change (p.trans q) _ = _
    rw [Path.trans_apply]
    split_ifs with ht'
    · have hz : t = 0 := Subtype.ext (by
        change (1 + t.val)/2 ≤ _ at ht'
        change t.val = 0
        linarith [t.property.1])
      subst t
      rw [Path.source]
      convert p.target using 2
      ext
      norm_num [lastHalf]
    · apply congrArg (fun u => q u)
      ext
      simp only [lastHalf]
      ring
  · ext u
    obtain ⟨t,rfl⟩ := StdSimplex.homeomorphI.symm.surjective u
    rw [face_apply,edge_interval,← Sweep.finish,hs,H.apply_one]
    rfl

end TwoLink.External.Hur
