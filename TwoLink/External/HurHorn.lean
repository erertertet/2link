module

public import TwoLink.External.SingularSimplex

/-!
# Filling singular horns

A retraction to the horn opposite vertex k simultaneously subtracts
the minimum of the other barycentric coordinates and moves the
removed weight to k. It fixes each prescribed face pointwise.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Convexity Singular

variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem incl_zero_iff (i : Fin (n+2)) (x : Delta (n+1)) :
    x.weights i = 0 ↔ ∃ y, incl i y = x := by
  change _ ↔ x ∈ Set.range (StdSimplex.map i.succAbove)
  rw [StdSimplex.mem_range_map_iff]
  simp

@[simp] theorem incl_zero (i : Fin (n+2)) (x : Delta n) :
    (incl i x).weights i = 0 := (incl_zero_iff i _).mpr ⟨_,rfl⟩

@[simp] theorem incl_weight (i : Fin (n+2)) (j : Fin (n+1)) (x : Delta n) :
    (incl i x).weights (i.succAbove j) = x.weights j :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

def dropVertex (i : Fin (n+2)) : C(Delta (n+1), Delta n) :=
  ⟨_, StdSimplex.continuous_map ℝ (Function.invFun i.succAbove)⟩

@[simp] theorem dropVertex_incl (i : Fin (n+2)) (x : Delta n) :
    dropVertex i (incl i x) = x := by
  change (x.map i.succAbove).map (Function.invFun i.succAbove) = x
  rw [← StdSimplex.map_comp,
    (Function.leftInverse_invFun Fin.succAbove_right_injective).comp_eq_id,
    StdSimplex.map_id]

theorem incl_dropVertex (i : Fin (n+2)) {x : Delta (n+1)} (h : x.weights i = 0) :
    incl i (dropVertex i x) = x := by
  obtain ⟨y,rfl⟩ := (incl_zero_iff i x).mp h
  rw [dropVertex_incl]

theorem incl_incl (i : Fin (n+3)) (j : Fin (n+2)) (x : Delta n) :
    incl (i.succAbove j) (incl (j.predAbove i) x) = incl i (incl j x) := by
  simp only [incl_apply,← StdSimplex.map_comp]
  exact congrArg (fun f => x.map f) (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))

theorem face_face (σ : Simplex (n+2) Y) (i : Fin (n+3)) (j : Fin (n+2)) :
    face (face σ (i.succAbove j)) (j.predAbove i) = face (face σ i) j :=
  ContinuousMap.ext fun x => congrArg σ (incl_incl i j x)

namespace Horn

variable (k : Fin (n+2))

def height (x : Delta (n+1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => x.weights (k.succAbove j))

theorem height_cont : Continuous (height k) := by
  let f := fun j (x : Delta (n+1)) => x.weights (k.succAbove j)
  have h := Continuous.finset_inf' (f := f) Finset.univ_nonempty
    (fun j _ => StdSimplex.continuous_weights_apply ℝ (k.succAbove j))
  exact (show (Finset.univ.inf' Finset.univ_nonempty f) = height k from
    funext (Finset.inf'_apply Finset.univ_nonempty f)) ▸ h

theorem height_nonneg (x : Delta (n+1)) : 0 ≤ height k x :=
  Finset.le_inf' _ _ (fun _ _ => by simp)

theorem height_le (x : Delta (n+1)) {i : Fin (n+2)} (hi : i ≠ k) :
    height k x ≤ x.weights i := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  exact Finset.inf'_le (fun j => x.weights (k.succAbove j)) (Finset.mem_univ j)

def coord (x : Delta (n+1)) (i : Fin (n+2)) : ℝ :=
  x.weights i + (if i = k then ((n : ℝ) + 2) * height k x else 0) - height k x

theorem coord_nonneg (x : Delta (n+1)) (i : Fin (n+2)) : 0 ≤ coord k x i := by
  unfold coord
  split_ifs with h
  · nlinarith [height_nonneg k x, x.weights_nonneg i,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (height_nonneg k x)]
  · simpa using height_le k x h

theorem coord_sum (x : Delta (n+1)) : ∑ i, coord k x i = 1 := by
  simp [coord, Finset.sum_sub_distrib, Finset.sum_add_distrib]

def retract (x : Delta (n+1)) : Delta (n+1) where
  weights := Finsupp.equivFunOnFinite.symm (coord k x)
  nonneg i := by simpa using coord_nonneg k x i
  total := by simpa [Finsupp.sum_fintype] using coord_sum k x

theorem retract_cont : Continuous (retract k) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous fun x : Delta (n+1) => (retract k x).weights i
  change Continuous fun x => coord k x i
  unfold coord
  by_cases h : i = k
  · simp only [h,ite_true]
    exact ((StdSimplex.continuous_weights_apply ℝ k).add
      (continuous_const.mul (height_cont k))).sub (height_cont k)
  · simp only [h,ite_false,add_zero]
    exact (StdSimplex.continuous_weights_apply ℝ i).sub (height_cont k)

theorem retract_incl {i : Fin (n+2)} (hi : i ≠ k) (x : Delta n) :
    retract k (incl i x) = incl i x := by
  have hz : height k (incl i x) = 0 := le_antisymm
    ((height_le k _ hi).trans_eq (incl_zero i x)) (height_nonneg k _)
  ext j
  simp [retract,coord,hz]

theorem retract_hits (x : Delta (n+1)) : ∃ i, i ≠ k ∧ (retract k x).weights i = 0 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => x.weights (k.succAbove j))
  have h : height k x = x.weights (k.succAbove j) := hj
  exact ⟨_, k.succAbove_ne j, by simp [retract,coord,h,k.succAbove_ne]⟩

/-- The horn matching equations, indexed by an unordered pair of distinct
excluded vertices. -/
def Compatible (l : Fin (n+3)) (D : Fin (n+3) → Simplex (n+1) Y) : Prop :=
  ∀ (i : Fin (n+3)) (j : Fin (n+2)), i ≠ l → i.succAbove j ≠ l →
    face (D (i.succAbove j)) (j.predAbove i) = face (D i) j

variable {l : Fin (n+3)} {D : Fin (n+3) → Simplex (n+1) Y}

theorem Compatible.agree (h : Compatible l D) {i j : Fin (n+3)}
    (hi : i ≠ l) (hj : j ≠ l) (x : Delta (n+2))
    (hxi : x.weights i = 0) (hxj : x.weights j = 0) :
    D i (dropVertex i x) = D j (dropVertex j x) := by
  by_cases he : j = i
  · rw [he]
  obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq he
  obtain ⟨y,rfl⟩ := (incl_zero_iff i x).mp hxi
  rw [incl_weight] at hxj
  obtain ⟨z,rfl⟩ := (incl_zero_iff p y).mp hxj
  rw [dropVertex_incl, ← incl_incl,dropVertex_incl]
  exact DFunLike.congr_fun (h i p hi hj).symm z

theorem fill (h : Compatible l D) :
    ∃ σ : Simplex (n+2) Y, ∀ i, i ≠ l → face σ i = D i := by
  let S (i : {j // j ≠ l}) := {x : Delta (n+2) | (retract l x).weights i.val = 0}
  have hc (x : Delta (n+2)) : ∃ i, x ∈ S i := by
    obtain ⟨i,hi,hi'⟩ := retract_hits l x
    exact ⟨⟨i,hi⟩,hi'⟩
  let π (i : {j // j ≠ l}) (x : Delta (n+2)) := D i.val (dropVertex i.val (retract l x))
  let f (x : Delta (n+2)) := π (hc x).choose x
  have eq (i : {j // j ≠ l}) {x} (hx : x ∈ S i) : f x = π i x :=
    h.agree (hc x).choose.property i.property _ (hc x).choose_spec hx
  have hf : Continuous f := by
    refine (locallyFinite_of_finite S).continuous (Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.mpr (hc x)) (fun i => ?_) (fun i => ?_)
    · exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i.val).comp
        (retract_cont l)) continuous_const
    · have hp : Continuous (π i) := (D i.val).continuous.comp
        ((dropVertex i.val).continuous.comp (retract_cont l))
      exact hp.continuousOn.congr fun _ hx => eq i hx
  refine ⟨⟨f,hf⟩,fun i hi => ContinuousMap.ext fun x => ?_⟩
  change f (incl i x) = D i x
  have hx : incl i x ∈ S ⟨i,hi⟩ := by
    change (retract l (incl i x)).weights i = 0
    rw [retract_incl l hi,incl_zero]
  rw [eq _ hx]
  change D i (dropVertex i (retract l (incl i x))) = _
  rw [retract_incl l hi,dropVertex_incl]

end Horn

end TwoLink.External.Hur
