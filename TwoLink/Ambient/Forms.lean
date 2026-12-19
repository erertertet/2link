module

public import TwoLink.Ambient.MatrixForms

/-!
# Definiteness kills the obstruction

The only cohomological data used here are the scalar cup-product formula,
exactness of a closed representative of zero, and realization of periods.
The zero-dimensional intersection form is allowed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

variable {H : Type} [AddCommGroup H] [Module ℝ H]

abbrev Intersection (H : Type) [AddCommGroup H] [Module ℝ H] := H →ₗ[ℝ] H →ₗ[ℝ] ℝ

def Definite (Q : Intersection H) : Prop :=
  (∀ x, x ≠ 0 → 0 < Q x x) ∨ (∀ x, x ≠ 0 → Q x x < 0)

theorem Definite.signed {Q : Intersection H} (h : Definite Q) :
    ∃ e : ℝ, (∀ x, 0 ≤ e * Q x x) ∧ (∀ x, e * Q x x = 0 → x = 0) := by
  have aux (e : ℝ) (p : ∀ x, x ≠ 0 → 0 < e * Q x x) :
      (∀ x, 0 ≤ e * Q x x) ∧ (∀ x, e * Q x x = 0 → x = 0) := by
    constructor
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      · exact (p _ hx).le
    · intro x he
      by_contra hx
      exact (p x hx).ne' he
  rcases h with h|h
  · exact ⟨1,aux _ fun x hx => by simpa using h x hx⟩
  · exact ⟨-1,aux _ fun x hx => by simpa using h x hx⟩

theorem Definite.sum_zero {Q : Intersection H} (h : Definite Q) {N : ℕ}
    (f : Fin N → Fin N → H) (hf : ∑ i, ∑ j, Q (f i j) (f i j) = 0) :
    ∀ i j, f i j = 0 := by
  obtain ⟨e,pos,det⟩ := h.signed
  have hz : ∑ i, ∑ j, e * Q (f i j) (f i j) = 0 := by
    simp only [← Finset.mul_sum, hf, mul_zero]
  have hn (i : Fin N) : 0 ≤ ∑ j, e * Q (f i j) (f i j) :=
    Finset.sum_nonneg fun _ _ => pos _
  intro i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp hz i (Finset.mem_univ i)
  exact det _ ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pos _).mp hi j (Finset.mem_univ j))

namespace Calculus

variable {R : Type} [Ring R] {C : Calculus R} {Q : Intersection H}

/-- Scalar de Rham data in degree two. Only the restriction of cls to
closed two-forms matters. -/
structure Cohomology (C : Calculus R) (Q : Intersection H) where
  cls : R → H
  square : ∀ x ∈ C.grade 2, C.d x = 0 → C.integral (x*x) = Q (cls x) (cls x)
  exact_of_zero : ∀ x ∈ C.grade 2, C.d x = 0 → cls x = 0 →
    ∃ y ∈ C.grade 1, C.d y = x

theorem Cohomology.trace_formula (B : C.Cohomology Q) {N : ℕ} {x : Square R N}
    (hg : x ∈ (C.matrix N).grade 2) (hs : Skew x) (hd : (C.matrix N).d x = 0) :
    (C.matrix N).integral (x*x) =
      -(∑ i, ∑ j, Q (B.cls (x i j)) (B.cls (x i j))) := by
  change C.matrixInt N _ = _
  simp only [matrixInt_apply, Matrix.mul_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hc : C.d (x i j) = 0 := congrArg (fun a : Square R N => a i j) hd
  rw [hs j i, mul_neg, map_neg, B.square _ (hg i j) hc]

/-- No matrix-valued Hodge or regularity theorem is assumed. Choose
ordinary primitives for the upper triangular entries and skew-reflect. -/
theorem Cohomology.exactTrace [IsAddTorsionFree R] (B : C.Cohomology Q)
    (s : C.Scalar) (h : Definite Q) (N : ℕ) : (C.matrix N).ExactTrace := by
  intro x hg hs hd hz
  have hx := (mat_anti s x).mp hs
  rw [B.trace_formula hg hx hd, neg_eq_zero] at hz
  have van := h.sum_zero (fun i j => B.cls (x i j)) hz
  have choices : ∃ y : Square R N, Skew y ∧
      ∀ i j, y i j ∈ C.grade 1 ∧ C.d (y i j) = -x i j := by
    apply choose_skew (fun i j u => u ∈ C.grade 1 ∧ C.d u = -x i j)
    · intro i
      have he := neg_eq_self.mp (hx i i).symm
      exact ⟨(C.grade _).zero_mem,by simp [he]⟩
    · rintro i j u ⟨hu,he⟩
      exact ⟨(C.grade _).neg_mem hu,by rw [map_neg, he, hx j i]⟩
    · intro i j _
      have hc : C.d (x i j) = 0 := congrArg (fun a : Square R N => a i j) hd
      obtain ⟨u,hu,he⟩ := B.exact_of_zero _ (hg i j) hc (van i j)
      exact ⟨-u,(C.grade _).neg_mem hu,by rw [map_neg,he]⟩
  obtain ⟨y,hy,hp⟩ := choices
  exact ⟨y,fun i j => (hp i j).1,(mat_anti s y).mpr hy,Matrix.ext fun i j => (hp i j).2⟩

/-- Surjectivity of integration of closed one-forms over the marked loops. -/
def FullPeriods {m : ℕ} (C : Calculus R) (per : Fin m → R →+ ℝ) : Prop :=
  ∀ b : Fin m → ℝ, ∃ x ∈ C.grade 1, C.d x = 0 ∧ ∀ i, per i x = b i

theorem FullPeriods.skew {m : ℕ} {per : Fin m → R →+ ℝ} (p : C.FullPeriods per)
    (s : C.Scalar) {N : ℕ} {B : Fin m → Square ℝ N} (hB : ∀ i, Skew (B i)) :
    ∃ x ∈ (C.matrix N).grade 1, (C.matrix N).adj x = -x ∧
      (C.matrix N).d x = 0 ∧ ∀ i, (per i).mapMatrix x = B i := by
  let P (i j : Fin N) (u : R) := u ∈ C.grade 1 ∧ C.d u = 0 ∧ ∀ k, per k u = B k i j
  have diag (i : Fin N) : P i i 0 := by
    refine ⟨(C.grade 1).zero_mem,map_zero _, fun k => ?_⟩
    rw [map_zero, (neg_eq_self.mp (hB k i i).symm)]
  have sym (i j : Fin N) (u : R) (hu : P i j u) : P j i (-u) := by
    refine ⟨(C.grade 1).neg_mem hu.1,by rw [map_neg,hu.2.1,neg_zero],fun k => ?_⟩
    rw [map_neg,hu.2.2 k,hB k j i]
  obtain ⟨x,hx,h⟩ := choose_skew P diag sym (fun i j _ => p (fun k => B k i j))
  exact ⟨x,fun i j => (h i j).1,(mat_anti s x).mpr hx,Matrix.ext fun i j => (h i j).2.1,
    fun k => Matrix.ext fun i j => (h i j).2.2 k⟩

end Calculus
end TwoLink.Ambient
