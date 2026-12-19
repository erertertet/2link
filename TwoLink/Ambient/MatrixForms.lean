module

public import TwoLink.Ambient.Flat
public import TwoLink.Ambient.PathMatrix

/-!
# From scalar differential forms to matrix-valued differential forms

The matrix rules, cyclic trace property and construction of skew matrices
are proved here. All topological inputs concern ordinary scalar forms.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Calculus

variable {R : Type} [Ring R] (C : Calculus R) (N : ℕ)

def matrixGrade (k : ℕ) : AddSubgroup (Square R N) where
  carrier := {x | ∀ i j, x i j ∈ C.grade k}
  zero_mem' _ _ := (C.grade k).zero_mem
  add_mem' hx hy i j := (C.grade k).add_mem (hx i j) (hy i j)
  neg_mem' hx i j := (C.grade k).neg_mem (hx i j)

def matrixAdj : Square R N →+ Square R N :=
  (Matrix.transposeAddEquiv (Fin N) (Fin N) R).toAddMonoidHom.comp C.adj.mapMatrix

def matrixInt : Square R N →+ ℝ := C.integral.comp (Matrix.traceAddMonoidHom (Fin N) R)

theorem matrixInt_apply (x : Square R N) : C.matrixInt N x = ∑ i, C.integral (x i i) := by
  change C.integral (∑ i, x i i) = _
  rw [map_sum]

theorem matrixAdj_apply (x : Square R N) (i j : Fin N) : C.matrixAdj N x i j = C.adj (x j i) :=
  rfl

def matrix : Calculus (Square R N) where
  grade := C.matrixGrade N
  d := C.d.mapMatrix
  adj := C.matrixAdj N
  integral := C.matrixInt N
  dd x := Matrix.ext fun i j => C.dd (x i j)
  dgrade hx i j := C.dgrade (hx i j)
  wedge {a b x y} hx hy i j := by
    rw [Matrix.mul_apply]
    exact (C.grade _).sum_mem fun k _ => C.wedge (hx i k) (hy k j)
  leibniz {b x y} hx hy := by
    apply Matrix.ext
    intro i j
    change C.d ((x*y) i j) = _
    rw [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => C.leibniz (hx i k) (hy k j)
  adj_d x := Matrix.ext fun i j => C.adj_d (x j i)
  adj_wedge {x y} hx hy := by
    apply Matrix.ext
    intro i j
    rw [matrixAdj_apply, Matrix.mul_apply, map_sum, Matrix.neg_apply, Matrix.mul_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => C.adj_wedge (hx j k) (hy k i)
  stokes x := by
    rw [matrixInt_apply]
    exact Finset.sum_eq_zero fun i _ => C.stokes (x i i)
  cyclic {x y} hx hy := by
    simp only [matrixInt_apply, Matrix.mul_apply, map_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      C.cyclic (hx i k) (hy k i)

variable {C N}

/-- Scalar forms have trivial transpose. -/
def Scalar (C : Calculus R) : Prop := ∀ x, C.adj x = x

theorem mat_anti (s : C.Scalar) (x : Square R N) :
    (C.matrix N).adj x = -x ↔ Skew x := by
  constructor
  · intro h i j
    have e := congrArg (fun A : Square R N => A j i) h
    exact (s _).symm.trans e
  · intro h
    exact Matrix.ext fun i j => (s _).trans (h j i)

/-- Assemble skew choices from an entrywise predicate invariant under
simultaneous transpose and negation. No division by two is required. -/
theorem choose_skew (P : Fin N → Fin N → R → Prop)
    (diag : ∀ i, P i i 0) (sym : ∀ i j x, P i j x → P j i (-x))
    (upper : ∀ i j, i < j → ∃ x, P i j x) :
    ∃ x : Square R N, Skew x ∧ ∀ i j, P i j (x i j) := by
  choose f hf using upper
  let x : Square R N := Matrix.of fun i j =>
    if h : i < j then f i j h else if k : j < i then -f j i k else 0
  refine ⟨x,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · simp [x,h,h.not_gt]
    · subst j
      simp [x]
    · simp [x,h,h.not_gt]
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · simpa [x,h] using hf i j h
    · subst j
      simpa [x] using diag i
    · simpa [x,h,h.not_gt] using sym j i _ (hf j i h)

end TwoLink.Ambient.Calculus
