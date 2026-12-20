module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The high-order flat locus in Sard's theorem

Repeated application of the mean value inequality gives a uniform
Hölder bound on the locus where all positive derivatives below order
k vanish. Taking k larger than the source dimension makes the image
have Hausdorff dimension strictly less than one.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology NNReal ENNReal
open Function Set Filter Metric MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U s : Set E}

/-- Vanishing of the first through the kth derivatives. -/
def Flat (f : E → F) (k : ℕ) (x : E) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0

lemma Flat.derivative {k : ℕ} {x : E} (h : Flat f (k+1) x) :
    Flat (fderiv ℝ f) k x := by
  intro j hj hk
  rw [← norm_eq_zero,norm_iteratedFDeriv_fderiv,h (j+1) (by omega) (by omega),norm_zero]

lemma Flat.first {k : ℕ} {x : E} (h : Flat f k x) (hk : 1 ≤ k) :
    fderiv ℝ f x = 0 := by
  rw [← norm_eq_zero,← norm_iteratedFDeriv_one,h 1 le_rfl hk,norm_zero]

theorem flat_bound (k : ℕ) (hc : Convex ℝ U) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ U, ContDiffAt ℝ (k+1 : ℕ) f z) (hb : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ C)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (h : Flat f k x) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k+1) := by
  induction k generalizing F y with
  | zero =>
    rw [zero_add,pow_one]
    refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hf z hz).differentiableAt (by simp)) ?_ hx hy
    intro z hz
    rw [← norm_iteratedFDeriv_one]
    exact hb z hz
  | succ k ih =>
    have hd (z : E) (hz : z ∈ U) : ContDiffAt ℝ (k+1 : ℕ) (fderiv ℝ f) z :=
      (hf z hz).fderiv_right (by simp)
    have he (z : E) (hz : z ∈ U) : ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ f) z‖ ≤ C := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb z hz
    rw [pow_succ,← mul_assoc]
    refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hf z (hc.segment_subset hx hy hz)).differentiableAt (by simp))
      ?_ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    intro z hz
    have hle : ‖z - x‖ ≤ ‖y - x‖ := by
      rw [← dist_eq_norm,← dist_eq_norm,dist_comm y]
      exact mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)
    have H := ih hd he (hc.segment_subset hx hy hz) h.derivative
    rw [h.first (by omega),sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) hC)

variable [FiniteDimensional ℝ E]

theorem flat_dimH_lt_one (ho : IsOpen U)
    (hf : ContDiffOn ℝ (Module.finrank ℝ E + 1 : ℕ) f U) (hs : s ⊆ U)
    (h : ∀ x ∈ s, Flat f (Module.finrank ℝ E) x) :
    dimH (f '' s) < 1 := by
  let k := Module.finrank ℝ E
  have hp : 0 < ((k+1 : ℕ) : ℝ≥0) := by positivity
  refine lt_of_le_of_lt (dimH_image_le_of_locally_holder_on hp ?_) ?_
  · intro x hx
    have hc : ContinuousAt (iteratedFDeriv ℝ (k+1) f) x :=
      (hf.contDiffAt (ho.mem_nhds (hs hx))).continuousAt_iteratedFDeriv (by simp [k])
    let C : ℝ≥0 := ‖iteratedFDeriv ℝ (k+1) f x‖₊ + 1
    have hl : ‖iteratedFDeriv ℝ (k+1) f x‖ < C := by simp [C]
    obtain ⟨r,hr,hn⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (ho.mem_nhds (hs hx)) (hc.norm.eventually (gt_mem_nhds hl)))
    refine ⟨C,ball x r ∩ s,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin,?_⟩
    intro y hy z hz
    have hC : (0 : ℝ) ≤ (C : ℝ) := by positivity
    have hb := flat_bound (f := f) k (convex_ball x r) hC
      (fun w hw => hf.contDiffAt (ho.mem_nhds (hn hw).1))
      (fun w hw => (show ‖iteratedFDeriv ℝ (k+1) f w‖ < C from (hn hw).2).le)
      hz.1 hy.1 (h z hz.2)
    rw [← dist_eq_norm,← dist_eq_norm] at hb
    rw [edist_dist,edist_dist,NNReal.coe_natCast,ENNReal.rpow_natCast]
    have he := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow dist_nonneg] at he
    exact he
  · rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top),one_mul,
      ENNReal.coe_natCast]
    apply (dimH_mono (subset_univ _)).trans_lt
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast Nat.lt_succ_self k

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem null_of_small_dimH (μ : Measure F) [μ.IsAddHaarMeasure] {A : Set F}
    (h : dimH A < Module.finrank ℝ F) : μ A = 0 := by
  apply measure_zero_of_dimH_lt (d := Module.finrank ℝ F)
  · simp only [NNReal.coe_natCast]
    exact Measure.absolutelyContinuous_isAddHaarMeasure μ _
  simpa only [ENNReal.coe_natCast] using h

theorem flat_null_order (μ : Measure F) [μ.IsAddHaarMeasure] [Nontrivial F]
    (ho : IsOpen U) (hf : ContDiffOn ℝ (Module.finrank ℝ E + 1 : ℕ) f U) (hs : s ⊆ U)
    (h : ∀ x ∈ s, Flat f (Module.finrank ℝ E) x) :
    μ (f '' s) = 0 := by
  refine null_of_small_dimH μ ((flat_dimH_lt_one ho hf hs h).trans_le ?_)
  exact_mod_cast Module.finrank_pos (R := ℝ) (M := F)

theorem flat_null (μ : Measure F) [μ.IsAddHaarMeasure] [Nontrivial F]
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hs : s ⊆ U)
    (h : ∀ x ∈ s, Flat f (Module.finrank ℝ E) x) :
    μ (f '' s) = 0 :=
  flat_null_order μ ho (hf.of_le (by simp)) hs h

end TwoLink.External.Sard
