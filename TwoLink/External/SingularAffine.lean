module

public import TwoLink.External.SingularSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Straight singular simplices in a standard simplex

A straight map is its affine interpolation on the vertices. Inserting
a new initial vertex defines the cone used for barycentric subdivision.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Convexity

variable {m n k : ℕ}

def point (w : Fin (n+1) → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := hn
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hs

def center (n : ℕ) : Delta n :=
  point (fun _ => ((n : ℝ) + 1)⁻¹) (by intro i; positivity) (by
    simp; exact mul_inv_cancel₀ (by positivity))

lemma center_weight (n : ℕ) (i : Fin (n+1)) :
    (center n).weights i = ((n : ℝ) + 1)⁻¹ := rfl

def combo (v : Fin (n+1) → Delta m) (x : Delta n) : Delta m :=
  point (fun j => ∑ i, x.weights i * (v i).weights j)
    (fun _ => Finset.sum_nonneg (fun i _ => mul_nonneg (x.weights_nonneg _)
      ((v i).weights_nonneg _))) (by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,StdSimplex.total_of_fintype,mul_one])

lemma combo_weight (v : Fin (n+1) → Delta m) (x : Delta n) (j : Fin (m+1)) :
    (combo v x).weights j = ∑ i, x.weights i * (v i).weights j := rfl

def interpolate (v : Fin (n+1) → Delta m) : Simplex n (Delta m) :=
  ⟨combo v,by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous fun x => (combo v x).weights j
    simp only [combo_weight]
    fun_prop⟩

lemma interpolate_weight (v : Fin (n+1) → Delta m) (x : Delta n) (j : Fin (m+1)) :
    ((interpolate v) x).weights j = ∑ i, x.weights i * (v i).weights j := rfl

@[simp] lemma interpolate_single (v : Fin (n+1) → Delta m) (i : Fin (n+1)) :
    interpolate v (StdSimplex.single i) = v i := by
  ext j
  simp [interpolate_weight,StdSimplex.weights_single,Finsupp.single_apply]

def Straight (f : Simplex n (Delta m)) : Prop :=
  ∀ x j, (f x).weights j = ∑ i, x.weights i * (f (StdSimplex.single i)).weights j

lemma straight_interpolate (v : Fin (n+1) → Delta m) : Straight (interpolate v) := by
  intro x j
  simp only [interpolate_weight,interpolate_single]

lemma straight_id (n : ℕ) : Straight (ContinuousMap.id (Delta n)) := by
  intro x j
  simp [StdSimplex.weights_single,Finsupp.single_apply]

lemma straight_incl (i : Fin (n+2)) : Straight (incl i) := by
  intro x j
  simp only [incl_single]
  simp only [incl_apply,StdSimplex.weights_map,Finsupp.mapDomain_fintype,
    _root_.sum_apply,StdSimplex.weights_single,Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp

lemma Straight.comp {f : Simplex n (Delta m)} {g : Simplex k (Delta n)}
    (hf : Straight f) (hg : Straight g) : Straight (f.comp g) := by
  intro x j
  simp only [ContinuousMap.comp_apply]
  rw [hf]
  simp_rw [hg x,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf,Finset.mul_sum]
  simp only [mul_assoc]

lemma Straight.ext {f g : Simplex n (Delta m)} (hf : Straight f) (hg : Straight g)
    (h : ∀ i, f (StdSimplex.single i) = g (StdSimplex.single i)) : f = g := by
  apply ContinuousMap.ext
  intro x
  ext j
  rw [hf,hg]
  simp only [h]

def vertices (σ : Simplex n (Delta m)) (i : Fin (n+1)) : Delta m :=
  σ (StdSimplex.single i)

def join (a : Delta m) (σ : Simplex n (Delta m)) : Simplex (n+1) (Delta m) :=
  interpolate (Fin.cons a (vertices σ))

lemma straight_join (a : Delta m) (σ : Simplex n (Delta m)) : Straight (join a σ) :=
  straight_interpolate _

@[simp] lemma join_zero (a : Delta m) (σ : Simplex n (Delta m)) :
    join a σ (StdSimplex.single 0) = a := by simp [join]

@[simp] lemma join_succ (a : Delta m) (σ : Simplex n (Delta m)) (i : Fin (n+1)) :
    join a σ (StdSimplex.single i.succ) = σ (StdSimplex.single i) := by
  simp [join,vertices]

lemma join_face_zero (a : Delta m) {σ : Simplex n (Delta m)} (h : Straight σ) :
    face (join a σ) 0 = σ := by
  apply Straight.ext ((straight_join _ _).comp (straight_incl _)) h
  intro i
  simp

lemma join_face_succ (a : Delta m) (σ : Simplex (n+1) (Delta m)) (i : Fin (n+2)) :
    face (join a σ) i.succ = join a (face σ i) := by
  apply Straight.ext ((straight_join _ _).comp (straight_incl _)) (straight_join _ _)
  intro j
  cases j using Fin.cases with
  | zero => simp [face]
  | succ j => simp [face,Fin.succ_succAbove_succ]

lemma join_edge_last (a : Delta m) (σ : Simplex 0 (Delta m)) :
    face (join a σ) 1 = ContinuousMap.const _ a := by
  apply ContinuousMap.ext
  intro x
  rw [Subsingleton.elim x (StdSimplex.single 0)]
  simp [face]

end TwoLink.Singular
