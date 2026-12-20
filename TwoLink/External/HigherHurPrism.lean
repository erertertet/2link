module

public import TwoLink.External.HurHorn

/-!
# Retraction of a simplex prism

In the prism over a simplex, decrease the heights and all simplex
weights simultaneously until the bottom or a side is reached, then
normalize the remaining weights. The factor two in the rate ensures
at least half the total weight remains. This gives an explicit
homotopy extension operator without any regularity assumption on the
target space.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur.Prism

open Singular Convexity Hur
open scoped unitInterval

variable {n : ℕ}

abbrev P (n : ℕ) := I × Delta n

def lowest (x : Delta n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x.weights i)

lemma continuous_lowest : Continuous (lowest (n := n)) := by
  let f := fun i (x : Delta n) => x.weights i
  have h := Continuous.finset_inf' (f := f) Finset.univ_nonempty
    (fun i _ => StdSimplex.continuous_weights_apply ℝ i)
  exact (show (Finset.univ.inf' Finset.univ_nonempty f) = lowest from
    funext (Finset.inf'_apply Finset.univ_nonempty f)) ▸ h

def step (p : P n) : ℝ := min (p.1.val / (2 * ((n:ℝ) + 1))) (lowest p.2)

lemma continuous_step : Continuous (step (n := n)) :=
  (continuous_fst.subtypeVal.div_const _).min (continuous_lowest.comp continuous_snd)

lemma step_nonneg (p : P n) : 0 ≤ step p := by
  refine le_min (div_nonneg p.1.property.1 (by positivity)) ?_
  exact Finset.le_inf' _ _ (fun _ _ => by simp)

lemma step_le (p : P n) (i : Fin (n+1)) : step p ≤ p.2.weights i :=
  (min_le_right _ _).trans (Finset.inf'_le (fun i => p.2.weights i) (Finset.mem_univ i))

lemma bound (p : P n) : 2 * ((n:ℝ)+1) * step p ≤ p.1.val := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)

lemma denominator (p : P n) : 0 < 1 - ((n:ℝ)+1) * step p := by
  linarith [bound p,p.1.property.2]

def time (p : P n) : I :=
  ⟨p.1.val - 2 * ((n:ℝ)+1) * step p,sub_nonneg.mpr (bound p),
    (sub_le_self _ (mul_nonneg (by positivity) (step_nonneg p))).trans p.1.property.2⟩

lemma continuous_time : Continuous (time (n := n)) :=
  (continuous_fst.subtypeVal.sub (continuous_const.mul continuous_step)).subtype_mk _

def coords (p : P n) (i : Fin (n+1)) : ℝ :=
  (p.2.weights i - step p) / (1 - ((n:ℝ)+1) * step p)

lemma coords_nonneg (p : P n) (i) : 0 ≤ coords p i :=
  div_nonneg (sub_nonneg.mpr (step_le p i)) (denominator p).le

lemma coords_sum (p : P n) : ∑ i, coords p i = 1 := by
  simp only [coords,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib]
  rw [← div_eq_mul_inv,div_eq_iff (denominator p).ne']
  simp

def point (p : P n) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm (coords p)
  nonneg i := by simpa using coords_nonneg p i
  total := by simpa [Finsupp.sum_fintype] using coords_sum p

lemma continuous_point : Continuous (point (n := n)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous fun p : P n => coords p i
  exact (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd).sub
    continuous_step).div (continuous_const.sub (continuous_const.mul continuous_step))
    (fun p => (denominator p).ne')

def retract : C(P n,P n) := ⟨fun p => (time p,point p),continuous_time.prodMk continuous_point⟩

lemma fixed {p : P n} (h : step p = 0) : retract p = p := by
  apply Prod.ext
  · apply Subtype.ext
    change (time p).val = p.1.val
    simp [time,h]
  · change point p = _
    ext i
    simp [point,coords,h]

lemma bottom (x : Delta n) : retract (0,x) = (0,x) := by
  apply fixed
  apply le_antisymm _ (step_nonneg _)
  exact (min_le_left _ _).trans_eq (zero_div _)

lemma side (t : I) (i : Fin (n+2)) (x : Delta n) :
    retract (t,incl i x) = (t,incl i x) :=
  fixed (le_antisymm ((step_le _ i).trans_eq (incl_zero i x)) (step_nonneg _))

lemma hits (p : P n) :
    (retract p).1 = 0 ∨ ∃ i, (retract p).2.weights i = 0 := by
  rcases le_total (p.1.val / (2 * ((n:ℝ)+1))) (lowest p.2) with h|h
  · left
    apply Subtype.ext
    change p.1.val - 2 * ((n:ℝ)+1) * step p = 0
    rw [step,min_eq_left h,mul_div_cancel₀ _ (by positivity),sub_self]
  · right
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => p.2.weights i)
    refine ⟨i,?_⟩
    change coords p i = 0
    rw [coords,step,min_eq_right h,show lowest p.2 = p.2.weights i from hi,sub_self,zero_div]

end TwoLink.External.HigherHur.Prism
