module

public import TwoLink.External.MorseNormal
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Euclidean coordinates for a real quadratic form

Partition the signed squares in Sylvester's normal form into the
negative and positive coordinates. Both dimensions may be zero.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped Classical
open Function Set

variable {ι : Type} [Fintype ι] {n : ℕ}

def reorder (e : Fin n ≃ ι) : (ι → ℝ) ≃ₗ[ℝ] E n :=
  (LinearEquiv.funCongrLeft ℝ ℝ e).trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv

lemma reorder_norm (e : Fin n ≃ ι) (x : ι → ℝ) : ‖reorder e x‖^2 = ∑ i, x i * x i := by
  rw [EuclideanSpace.norm_sq_eq,← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖x (e i)‖^2 = _
    rw [Real.norm_eq_abs,sq_abs,sq]

def partition (p : ι → Prop) [DecidablePred p] :
    (ι → ℝ) ≃ₗ[ℝ] ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) where
  toEquiv := Equiv.piEquivPiSubtypeProd p (fun _ => ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma signs (w : ι → ℝ) (hw : ∀ i, w i = -1 ∨ w i = 1) (hd : Fintype.card ι = n) :
    ∃ k ≤ n, ∃ e : (ι → ℝ) ≃ₗ[ℝ] ModelSpace n k,
      ∀ x, QuadraticMap.weightedSumSquares ℝ w x = ‖(e x).2‖^2 - ‖(e x).1‖^2 := by
  let p (i : ι) := w i = -1
  let k := Fintype.card {i // p i}
  have hk : k ≤ n := (Fintype.card_subtype_le p).trans_eq hd
  have hl : Fintype.card {i // ¬p i} = n-k := by rw [Fintype.card_subtype_compl,hd]
  let a := reorder (Fintype.equivFin {i // p i}).symm
  let b := reorder (Fintype.equivFinOfCardEq hl).symm
  refine ⟨k,hk,(partition p).trans (a.prodCongr b),fun x => ?_⟩
  change QuadraticMap.weightedSumSquares ℝ w x =
    ‖b (fun i => x i.val)‖^2 - ‖a (fun i => x i.val)‖^2
  rw [QuadraticMap.weightedSumSquares_apply,← Fintype.sum_subtype_add_sum_subtype p]
  have hm (i : {i // p i}) : w i.val = -1 := i.property
  have hp (i : {i // ¬p i}) : w i.val = 1 := (hw i).resolve_left i.property
  unfold b a
  rw [reorder_norm,reorder_norm]
  simp only [hm,hp,smul_eq_mul,neg_mul,one_mul,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]

theorem diagonalize (B : E n ≃L[ℝ] Dual n) (hs : ∀ u v, B u v = B v u) :
    ∃ k ≤ n, ∃ e : E n ≃L[ℝ] ModelSpace n k,
      ∀ x, B x x = ‖(e x).2‖^2 - ‖(e x).1‖^2 := by
  let A : LinearMap.BilinMap ℝ (E n) ℝ :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap.comp B.toLinearEquiv.toLinearMap
  have hA : QuadraticMap.associated (R := ℝ) A.toQuadraticMap = A :=
    QuadraticMap.associated_left_inverse ℝ (B₁ := A) hs
  have hn : (QuadraticMap.associated (R := ℝ) A.toQuadraticMap).SeparatingLeft := by
    rw [hA]
    intro x hx
    exact B.injective ((ContinuousLinearMap.ext hx).trans (map_zero B).symm)
  obtain ⟨w,hw,⟨e⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared
    A.toQuadraticMap hn
  have hd : Fintype.card (Fin (Module.finrank ℝ (E n))) = n :=
    (Fintype.card_fin _).trans finrank_euclideanSpace_fin
  obtain ⟨k,hk,h,he⟩ := signs w hw hd
  exact ⟨k,hk,(e.toLinearEquiv.trans h).toContinuousLinearEquiv,fun x =>
    (e.map_app x).symm.trans (he _)⟩

end TwoLink.External.Morse
