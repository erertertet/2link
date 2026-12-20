module

public import TwoLink.External.MorseHandleModel

/-!
# The compact standard handle and its radial frontier

A buffer of twice the height of the working band ensures the wall in
that band lies strictly inside the chosen normal coordinate chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Hyperbola

open scoped ContDiff Topology
open Set Filter Metric

variable {k l : ℕ} {d : ℝ} {z : E k × E l}

def block (k l : ℕ) (d : ℝ) :=
  {z : E k × E l | |height z| ≤ 2*d ∧ width z ≤ d^2}

lemma block_closed (k l : ℕ) (d : ℝ) : IsClosed (block k l d) :=
  (isClosed_le height_smooth.continuous.abs continuous_const).inter
    (isClosed_le width_smooth.continuous continuous_const)

lemma block_bound (hz : z ∈ block k l d) : ‖z‖^2 ≤ 3*d := by
  have hd : 0 ≤ 2*d := (abs_nonneg _).trans hz.1
  have hh := (sq_le_sq₀ (abs_nonneg _) hd).mpr hz.1
  rw [sq_abs,height] at hh
  have hw : ‖z.1‖^2 * ‖z.2‖^2 ≤ d^2 := hz.2
  have hu : ‖z.1‖^2 + ‖z.2‖^2 ≤ 3*d := by
    apply (sq_le_sq₀ (by positivity) (by linarith : 0 ≤ 3*d)).mp
    nlinarith [sq_nonneg d]
  rw [Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hu
  rw [max_eq_left h]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hu

lemma block_compact (k l : ℕ) (hd : 0 < d) : IsCompact (block k l d) := by
  apply (isCompact_closedBall (0 : E k × E l) (Real.sqrt (3*d))).of_isClosed_subset
    (block_closed k l d)
  intro z hz
  rw [mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact block_bound hz

lemma small_block {U : Set (E k × E l)} (hu : U ∈ 𝓝 0) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧ block k l d ⊆ U := by
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp hu
  let d := min (ρ^2/4) (r/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd' : d ≤ ρ^2/4 := min_le_left _ _
  refine ⟨d,hd,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro z hz
  apply hρ'
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hρ.le]
  exact (block_bound hz).trans_lt (by linarith)

lemma narrower (hw : 0 < width z) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), width (t • z) < width z := by
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  have he : width (t • z) = t^4 * width z := by
    simp only [width,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    ring
  rw [he]
  exact mul_lt_of_lt_one_left hw (pow_lt_one₀ ht.1.le ht.2 (by decide))

lemma radial_tendsto (z : E k × E l) : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
  have hc : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
  simpa only [one_smul] using (hc.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))

end TwoLink.External.Morse.Hyperbola
