module

public import TwoLink.External.MorseCancelShift

/-!
# The radial shifts normal to the two faces of a stage
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Axis

open scoped ContDiff Topology
open Set Filter Function Hyperbola

variable {k l : ℕ} {v : E k} {t : ℝ}

def radial (v : E k) (t : ℝ) := (Real.sqrt (‖v‖^2+t)/‖v‖) • v

lemma radial_zero (hv : v ≠ 0) : radial v 0 = v := by
  simp [radial,Real.sqrt_sq (norm_nonneg v),norm_ne_zero_iff.mpr hv]

lemma radial_norm (hv : v ≠ 0) (h : 0 ≤ ‖v‖^2+t) :
    ‖radial v t‖^2 = ‖v‖^2+t := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv),Real.sq_sqrt h]

lemma radial_scale {w : E k} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (hw : w = r • v) :
    radial w t = Real.sqrt (r^2+t) • v := by
  have h : ‖w‖ = r := by
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  rw [radial,h,hw,smul_smul,div_mul_cancel₀ _ hr.ne']

lemma radial_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : F} {v : F → E k} {t : F → ℝ} (hv : ContDiffAt ℝ ∞ v z) (ht : ContDiffAt ℝ ∞ t z)
    (hn : v z ≠ 0) (hp : 0 < ‖v z‖^2+t z) :
    ContDiffAt ℝ ∞ (fun y => radial (v y) (t y)) z :=
  ((((hv.norm_sq ℝ).add ht).sqrt hp.ne').div (hv.norm ℝ hn) (norm_ne_zero_iff.mpr hn)).smul hv

def positive (q : (E k × E l) × ℝ) := (q.1.1,radial q.1.2 q.2)

def negative (q : (E k × E l) × ℝ) := (radial q.1.1 (-q.2),q.1.2)

def top (k l : ℕ) := {z : E k × E l | z.2 ≠ 0}

def bottom (k l : ℕ) := {z : E k × E l | z.1 ≠ 0}

lemma top_open (k l : ℕ) : IsOpen (top k l) :=
  isClosed_singleton.isOpen_compl.preimage continuous_snd

lemma bottom_open (k l : ℕ) : IsOpen (bottom k l) :=
  isClosed_singleton.isOpen_compl.preimage continuous_fst

lemma positive_zero (z : E k × E l) (hz : z ∈ top k l) : positive (z,0) = z :=
  Prod.ext rfl (radial_zero hz)

lemma negative_zero (z : E k × E l) (hz : z ∈ bottom k l) : negative (z,0) = z := by
  simp only [negative,neg_zero,radial_zero (show z.1 ≠ 0 from hz)]

lemma positive_near (z : E k × E l) (hz : z ∈ top k l) :
    ∀ᶠ q in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ positive q ∧
      height (positive q) = height q.1 + q.2 := by
  have hc : Continuous (fun q : (E k × E l) × ℝ => ‖q.1.2‖^2+q.2) := by fun_prop
  have hp : 0 < ‖z.2‖^2+0 := by rw [add_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  filter_upwards [((top_open k l).preimage continuous_fst).eventually_mem hz,
    (hc.continuousAt (x := (z,0))).eventually (lt_mem_nhds hp)] with q hq ht
  have hm : q.1.2 ≠ 0 := hq
  refine ⟨contDiffAt_fst.fst.prodMk (radial_smooth contDiffAt_fst.snd contDiffAt_snd hm ht),?_⟩
  dsimp only [height,positive]
  rw [radial_norm hm (le_of_lt ht)]
  ring

lemma negative_near (z : E k × E l) (hz : z ∈ bottom k l) :
    ∀ᶠ q in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ negative q ∧
      height (negative q) = height q.1 + q.2 := by
  have hc : Continuous (fun q : (E k × E l) × ℝ => ‖q.1.1‖^2 + -q.2) := by fun_prop
  have hp : 0 < ‖z.1‖^2 + -(0:ℝ) := by
    rw [neg_zero,add_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  filter_upwards [((bottom_open k l).preimage continuous_fst).eventually_mem hz,
    (hc.continuousAt (x := (z,0))).eventually (lt_mem_nhds hp)] with q hq ht
  have hm : q.1.1 ≠ 0 := hq
  refine ⟨(radial_smooth contDiffAt_fst.fst contDiffAt_snd.neg hm ht).prodMk contDiffAt_fst.snd,?_⟩
  dsimp only [height,negative]
  rw [radial_norm hm (le_of_lt ht)]
  ring

end TwoLink.External.Morse.Axis
