module

public import TwoLink.External.HurHorn

/-!
# Sweeping a triangle by an interval of paths

Parameterize the triangle by a square. The first path traverses edges
01 and 12 at double speed and the last traverses edge 02. The only
nontrivial fibres are the vertical sides over the two endpoints.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur.Sweep

open Convexity Singular
open scoped unitInterval

def peak (x : I) := min (2 * x.val) (2 - 2 * x.val)

theorem peak_nonneg (x : I) : 0 ≤ peak x := by
  apply le_min <;> linarith [x.property.1,x.property.2]

theorem peak_zero (x : I) (h : peak x = 0) : x = 0 ∨ x = 1 := by
  rcases min_choice (2 * x.val) (2 - 2 * x.val) with h' | h'
  · left
    apply Subtype.ext
    change x.val = 0
    unfold peak at h
    linarith
  · right
    apply Subtype.ext
    change x.val = 1
    unfold peak at h
    linarith

def mid (u : I × I) := (1 - u.1.val) * peak u.2

def weight (u : I × I) : Fin 3 → ℝ :=
  ![1 - u.2.val - mid u / 2, mid u, u.2.val - mid u / 2]

theorem weight_nonneg (u : I × I) (i : Fin 3) : 0 ≤ weight u i := by
  have h : mid u ≤ peak u.2 :=
    mul_le_of_le_one_left (peak_nonneg _) (sub_le_self _ u.1.property.1)
  fin_cases i
  · change 0 ≤ 1 - u.2.val - mid u / 2
    linarith [h.trans (min_le_right _ _)]
  · exact mul_nonneg (sub_nonneg.mpr u.1.property.2) (peak_nonneg u.2)
  · change 0 ≤ u.2.val - mid u / 2
    linarith [h.trans (min_le_left _ _)]

theorem weight_sum (u : I × I) : ∑ i, weight u i = 1 := by
  rw [Fin.sum_univ_three]
  change 1 - u.2.val - mid u / 2 + mid u + (u.2.val - mid u / 2) = 1
  ring

def point (u : I × I) : Delta 2 where
  weights := Finsupp.equivFunOnFinite.symm (weight u)
  nonneg i := by simpa using weight_nonneg u i
  total := by simpa [Finsupp.sum_fintype] using weight_sum u

theorem point_cont : Continuous point := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous fun u => weight u i
  fin_cases i <;> simp [weight,mid,peak] <;> fun_prop

def sweep : C(I × I,Delta 2) := ⟨point,point_cont⟩

theorem eq_of_coords {x y : Delta 2} (h₁ : x.weights 1 = y.weights 1)
    (h₂ : x.weights 2 = y.weights 2) : x = y := by
  ext i
  fin_cases i
  · have hx := x.total_of_fintype
    have hy := y.total_of_fintype
    rw [Fin.sum_univ_three] at hx hy
    change x.weights 0 = y.weights 0
    linarith
  · exact h₁
  · exact h₂

theorem onto : Function.Surjective sweep := by
  intro y
  have hs := y.total_of_fintype
  rw [Fin.sum_univ_three] at hs
  have h₀ := y.weights_nonneg 0
  have h₁ := y.weights_nonneg 1
  have h₂ := y.weights_nonneg 2
  let x : I := ⟨y.weights 2 + y.weights 1 / 2, by constructor <;> linarith⟩
  have hx : x.val = y.weights 2 + y.weights 1 / 2 := rfl
  have hm : y.weights 1 ≤ peak x := by apply le_min <;> linarith
  obtain ⟨t,ht⟩ : ∃ t : I, mid (t,x) = y.weights 1 := by
    rcases (peak_nonneg x).eq_or_lt with h | h
    · exact ⟨1, by simp only [mid,h.symm,mul_zero]; linarith⟩
    refine ⟨⟨1 - y.weights 1 / peak x, ?_⟩,?_⟩
    · exact ⟨sub_nonneg.mpr ((div_le_one h).mpr hm),
        sub_le_self _ (div_nonneg h₁ h.le)⟩
    · change (1 - (1 - y.weights 1 / peak x)) * peak x = _
      rw [sub_sub_cancel,div_mul_cancel₀ _ h.ne']
  refine ⟨(t,x), eq_of_coords ht ?_⟩
  change x.val - mid (t,x) / 2 = y.weights 2
  linarith

theorem quotient : Topology.IsQuotientMap sweep := by
  have : T2Space (Delta 2) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact sweep.continuous.isClosedMap.isQuotientMap sweep.continuous onto

theorem factors {Y : Type} (f : I × I → Y)
    (h₀ : ∀ s t, f (s,0) = f (t,0)) (h₁ : ∀ s t, f (s,1) = f (t,1)) :
    Function.FactorsThrough f sweep := by
  rintro ⟨s,x⟩ ⟨t,z⟩ h
  have he : mid (s,x) = mid (t,z) :=
    congrArg (fun u : Delta 2 => u.weights 1) h
  have hx : x.val - mid (s,x) / 2 = z.val - mid (t,z) / 2 :=
    congrArg (fun u : Delta 2 => u.weights 2) h
  obtain rfl : x = z := Subtype.ext (by linarith)
  by_cases hz : peak x = 0
  · rcases peak_zero x hz with rfl | rfl
    · apply h₀
    · apply h₁
  have hst : 1 - s.val = 1 - t.val := mul_right_cancel₀ hz he
  rw [show s = t from Subtype.ext (by linarith)]

theorem interval_weight (x : I) : (StdSimplex.homeomorphI.symm x).weights 1 = x.val := by
  rw [← StdSimplex.homeomorphI_apply_coe,Homeomorph.apply_symm_apply]

theorem start_left (x r : I) (hx : x.val ≤ 1/2) (hr : r.val = 2 * x.val) :
    sweep (0,x) = incl 2 (StdSimplex.homeomorphI.symm r) := by
  have hm : mid (0,x) = 2 * x.val := by
    change (1 - (0 : ℝ)) * min _ _ = _
    rw [sub_zero,one_mul,min_eq_left (by linarith)]
  apply eq_of_coords
  · change mid (0,x) =
      (incl 2 (StdSimplex.homeomorphI.symm r)).weights ((2 : Fin 3).succAbove 1)
    rw [incl_weight,interval_weight,hm,hr]
  · rw [incl_zero]
    change x.val - mid (0,x) / 2 = 0
    linarith

theorem start_right (x r : I) (hx : 1/2 ≤ x.val) (hr : r.val = 2 * x.val - 1) :
    sweep (0,x) = incl 0 (StdSimplex.homeomorphI.symm r) := by
  have hm : mid (0,x) = 2 - 2 * x.val := by
    change (1 - (0 : ℝ)) * min _ _ = _
    rw [sub_zero,one_mul,min_eq_right (by linarith)]
  apply eq_of_coords
  · change mid (0,x) =
      (incl 0 (StdSimplex.homeomorphI.symm r)).weights ((0 : Fin 3).succAbove 0)
    rw [incl_weight]
    have h := (StdSimplex.homeomorphI.symm r).total_fin_two
    rw [interval_weight] at h
    linarith
  · change x.val - mid (0,x) / 2 =
      (incl 0 (StdSimplex.homeomorphI.symm r)).weights ((0 : Fin 3).succAbove 1)
    rw [incl_weight,interval_weight]
    linarith

theorem finish (x : I) : sweep (1,x) = incl 1 (StdSimplex.homeomorphI.symm x) := by
  have hm : mid (1,x) = 0 := by simp [mid]
  apply eq_of_coords
  · rw [incl_zero]
    exact hm
  · change x.val - mid (1,x) / 2 =
      (incl 1 (StdSimplex.homeomorphI.symm x)).weights ((1 : Fin 3).succAbove 1)
    rw [incl_weight,interval_weight,hm]
    ring

theorem left (t : I) : sweep (t,0) = sweep (1,0) := by
  apply eq_of_coords
  · change mid (t,0) = mid (1,0)
    norm_num [mid,peak]
  · change (0 : I).val - mid (t,0) / 2 = (0 : I).val - mid (1,0) / 2
    norm_num [mid,peak]

theorem right (t : I) : sweep (t,1) = sweep (1,1) := by
  apply eq_of_coords
  · change mid (t,1) = mid (1,1)
    norm_num [mid,peak]
  · change (1 : I).val - mid (t,1) / 2 = (1 : I).val - mid (1,1) / 2
    norm_num [mid,peak]

end TwoLink.External.Hur.Sweep
