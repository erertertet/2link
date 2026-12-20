module

public import TwoLink.External.SingularHZero

/-!
# Capping with an integral two-cocycle

Evaluate on the first three vertices and retain the face beginning at
the third vertex. The tetrahedron cocycle identity accounts for the
first three terms in the boundary. All remaining terms are the faces
of the retained simplex.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cap

open Convexity

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

structure Cocycle (X : Type) [TopologicalSpace X] where
  eval : Chain 2 X →+ ℤ
  closed : ∀ w, eval (d 2 w) = 0

def Cocycle.pull (u : Cocycle Y) (f : C(X,Y)) : Cocycle X where
  eval := u.eval.comp (push 2 f)
  closed w := by rw [AddMonoidHom.comp_apply,← d_push,u.closed]

def restrict {k : ℕ} (σ : Simplex n X) (i : Fin (k+1) → Fin (n+1)) : Simplex k X :=
  σ.comp ⟨_,StdSimplex.continuous_map ℝ i⟩

lemma restrict_comp {k m : ℕ} (σ : Simplex n X) (i : Fin (k+1) → Fin (n+1))
    (j : Fin (m+1) → Fin (k+1)) :
    restrict (restrict σ i) j = restrict σ (i ∘ j) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg σ (StdSimplex.map_comp x j i).symm

def front (σ : Simplex (n+2) X) : Simplex 2 X :=
  restrict σ (Fin.castLE (by omega))

def back (σ : Simplex (n+2) X) : Simplex n X :=
  restrict σ (fun i => i.succ.succ)

def tetra (σ : Simplex (n+3) X) : Simplex 3 X :=
  restrict σ (Fin.castLE (by omega))

def early (n : ℕ) (i : Fin 3) : Fin (n+4) := Fin.castLE (by omega) i

lemma front_early (σ : Simplex (n+3) X) (i : Fin 3) :
    front (face σ (early n i)) = face (tetra σ) i.castSucc := by
  change restrict (restrict σ (early n i).succAbove) _ =
    restrict (restrict σ _) i.castSucc.succAbove
  rw [restrict_comp,restrict_comp]
  apply congrArg (restrict σ)
  funext j
  simp only [Function.comp_apply,early]
  by_cases h : j < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
    Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
  rfl

lemma back_early (σ : Simplex (n+3) X) (i : Fin 3) :
    back (face σ (early n i)) = face (back σ) 0 := by
  change restrict (restrict σ (early n i).succAbove) (fun i => i.succ.succ) =
    restrict (restrict σ (fun i => i.succ.succ)) (0 : Fin (n+2)).succAbove
  rw [restrict_comp,restrict_comp]
  apply congrArg (restrict σ)
  funext j
  simp only [Function.comp_apply,early,Fin.succAbove_zero]
  rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val+1+1; omega)]

lemma front_last (σ : Simplex (n+3) X) : face (tetra σ) 3 = front σ := by
  change restrict (restrict σ _) (3 : Fin 4).succAbove = restrict σ _
  rw [restrict_comp]
  apply congrArg (restrict σ)
  funext j
  simp only [Function.comp_apply]
  rw [Fin.succAbove_of_castSucc_lt _ _ (by exact j.isLt)]
  rfl

lemma front_late (σ : Simplex (n+3) X) (i : Fin (n+1)) :
    front (face σ i.succ.succ.succ) = front σ := by
  change restrict (restrict σ i.succ.succ.succ.succAbove) _ = restrict σ _
  rw [restrict_comp]
  apply congrArg (restrict σ)
  funext j
  simp only [Function.comp_apply]
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < i.val+1+1+1; omega)]
  rfl

lemma back_late (σ : Simplex (n+3) X) (i : Fin (n+1)) :
    back (face σ i.succ.succ.succ) = face (back σ) i.succ := by
  change restrict (restrict σ i.succ.succ.succ.succAbove) (fun j => j.succ.succ) =
    restrict (restrict σ (fun j => j.succ.succ)) i.succ.succAbove
  rw [restrict_comp,restrict_comp]
  apply congrArg (restrict σ)
  funext j
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> apply Fin.ext <;> simp_all only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega

def cap (u : Cocycle X) (n : ℕ) : Chain (n+2) X →+ Chain n X :=
  lift fun σ => u.eval (single (front σ)) • single (back σ)

lemma cap_single (u : Cocycle X) (σ : Simplex (n+2) X) :
    cap u n (single σ) = u.eval (single (front σ)) • single (back σ) :=
  lift_single _ _

lemma cap_natural (u : Cocycle Y) (f : C(X,Y)) (c : Chain (n+2) X) :
    cap u n (push _ f c) = push n f (cap (u.pull f) n c) := by
  have he : (cap u n).comp (push _ f) = (push n f).comp (cap (u.pull f) n) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,push_single,cap_single,cap_single,
      map_zsmul,push_single,Cocycle.pull,AddMonoidHom.comp_apply,push_single]
    rfl
  exact DFunLike.congr_fun he c

lemma eval_sum (u : Cocycle X) (σ : Simplex (n+3) X) :
    u.eval (single (front (face σ (early n 0)))) -
    u.eval (single (front (face σ (early n 1)))) +
    u.eval (single (front (face σ (early n 2)))) =
      u.eval (single (front σ)) := by
  have e := u.closed (single (tetra σ))
  rw [d_tetrahedron,map_sub,map_add,map_sub,front_last,sub_eq_zero] at e
  rw [front_early,front_early,front_early]
  exact e

lemma d_three (σ : Simplex (n+3) X) :
    d (n+2) (single σ) =
      single (face σ (early n 0)) - single (face σ (early n 1)) + single (face σ (early n 2))
      + ∑ i : Fin (n+1), (-1 : ℤ)^i.succ.val • single (face σ i.succ.succ.succ) := by
  rw [d_single,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h (i : Fin (n+1)) : (-1:ℤ)^i.succ.succ.succ.val = (-1:ℤ)^i.succ.val := by
    simp [pow_succ]
  simp only [h]
  change (-1:ℤ)^0 • single (face σ (early n 0)) + ((-1:ℤ)^1 • single (face σ (early n 1)) +
    ((-1:ℤ)^2 • single (face σ (early n 2)) + _)) = _
  rw [neg_one_sq,pow_zero,pow_one,one_smul,neg_smul,one_smul,one_smul]
  abel

lemma cap_d_single (u : Cocycle X) (σ : Simplex (n+3) X) :
    cap u n (d (n+2) (single σ)) = d n (cap u (n+1) (single σ)) := by
  rw [d_three,map_add,map_add,map_sub,map_sum,cap_single,cap_single,cap_single,
    back_early,back_early,back_early,← sub_smul,← add_smul,eval_sum,cap_single,
    map_zsmul,d_single]
  conv_rhs => rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,smul_add,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,cap_single,front_late,back_late,smul_comm]

theorem cap_d (u : Cocycle X) (c : Chain (n+3) X) :
    cap u n (d (n+2) c) = d n (cap u (n+1) c) := by
  have h : (cap u n).comp (d (n+2)) = (d n).comp (cap u (n+1)) :=
    chain_ext (cap_d_single u)
  exact DFunLike.congr_fun h c

end TwoLink.Singular.Cap
