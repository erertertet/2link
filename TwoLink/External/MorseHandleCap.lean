module

public import TwoLink.External.MorseHandleBlock
public import TwoLink.External.SurgeryPolar

/-!
# Parametrizing a lower face of a hyperbolic handle

At height -d, the second radius is the free radial coordinate. Compress
its allowed open ball from the entire normal space. The identical
compression in the opposite chart makes the overlap the standard
surgery transition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Hyperbola

open Set Filter Metric SurgerySpace Manifold
open scoped ContDiff Topology Manifold

variable {p q : ℕ} {d : ℝ}

def limit (d : ℝ) := radius (-d) (d^2)

lemma limit_pos (hd : 0 < d) : 0 < limit d := radius_pos _ (sq_pos_of_pos hd)

lemma limit_eq (hd : 0 < d) : (limit d)^2 * ((limit d)^2+d) = d^2 := by
  simpa [limit] using radius_quad (-d) (sq_pos_of_pos hd)

lemma limit_iff (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    s < limit d ↔ (s^2+d)*s^2 < d^2 := by
  rw [← sq_lt_sq₀ hs (limit_pos hd).le,← limit_eq hd]
  have hl : 0 < (limit d)^2 := sq_pos_of_pos (limit_pos hd)
  constructor
  · intro h
    rw [mul_comm (limit d ^ 2)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) h (sq_nonneg _) (by positivity)
  intro h
  by_contra! hn
  exact (not_le_of_gt h) (by
    rw [mul_comm (limit d ^ 2)]
    exact mul_le_mul (by linarith) hn hl.le (by positivity))

def compress (q : ℕ) (d : ℝ) := OpenPartialHomeomorph.univBall (0:E (q+1)) (limit d)

lemma compress_source (v : E (q+1)) : v ∈ (compress q d).source := by simp [compress]

lemma compress_target (q : ℕ) (hd : 0 < d) :
    (compress q d).target = ball 0 (limit d) :=
  OpenPartialHomeomorph.univBall_target _ (limit_pos hd)

lemma compress_small (hd : 0 < d) (v : E (q+1)) : ‖compress q d v‖ < limit d := by
  rw [← mem_ball_zero_iff,← compress_target q hd]
  exact (compress q d).map_source (compress_source _)

lemma compress_smooth (q : ℕ) (d : ℝ) : ContDiff ℝ ∞ (compress q d) :=
  OpenPartialHomeomorph.contDiff_univBall

lemma decompress_smooth (d : ℝ) {w : E (q+1)} (h : ‖w‖ < limit d) :
    ContDiffAt ℝ ∞ (compress q d).symm w :=
  OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h))

def cap (d : ℝ) (z : Patch p q) : E (p+1) × E (q+1) :=
  (Real.sqrt (‖compress q d z.2‖^2 + d) • z.1.val,compress q d z.2)

def readCap (d : ℝ) (v : E (p+1) × E (q+1)) : Patch p q :=
  (unit v.1,(compress q d).symm v.2)

lemma cap_first (hd : 0 < d) (z : Patch p q) :
    ‖(cap d z).1‖^2 = ‖compress q d z.2‖^2 + d := by
  rw [cap,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    norm_eq_of_mem_sphere z.1,mul_one,Real.sq_sqrt (by positivity)]

lemma cap_height (hd : 0 < d) (z : Patch p q) : height (cap d z) = -d := by
  rw [height,cap_first hd]
  change ‖compress q d z.2‖^2 - _ = _
  ring

lemma cap_width (hd : 0 < d) (z : Patch p q) : width (cap d z) < d^2 := by
  rw [width,cap_first hd]
  exact (limit_iff hd (norm_nonneg _)).mp (compress_small hd z.2)

lemma cap_mem (hd : 0 < d) (z : Patch p q) : cap d z ∈ block (p+1) (q+1) d := by
  refine ⟨?_,(cap_width hd z).le⟩
  rw [cap_height hd,abs_neg,abs_of_pos hd]
  linarith

lemma read_cap (hd : 0 < d) (z : Patch p q) : readCap d (cap d z) = z := by
  apply Prod.ext
  · exact unit_smul z.1 (Real.sqrt_pos_of_pos (by positivity))
  exact (compress q d).left_inv (compress_source _)

lemma cap_properties {v : E (p+1) × E (q+1)} (hd : 0 < d)
    (hh : height v = -d) (hw : width v < d^2) :
    v.1 ≠ 0 ∧ ‖v.2‖ < limit d ∧ cap d (readCap d v) = v := by
  have he : ‖v.2‖^2+d = ‖v.1‖^2 := by unfold height at hh; linarith
  have hn : v.1 ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg v.1,sq_nonneg ‖v.2‖])
  have hb : ‖v.2‖ < limit d := (limit_iff hd (norm_nonneg _)).mpr (by rw [he]; exact hw)
  have hm : v.2 ∈ (compress q d).target := by rwa [compress_target q hd,mem_ball_zero_iff]
  refine ⟨hn,hb,?_⟩
  simp only [cap,readCap,(compress q d).right_inv hm,he,Real.sqrt_sq (norm_nonneg _),
    unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

lemma cap_smooth (p q : ℕ) (hd : 0 < d) :
    ContMDiff (Model p q) 𝓘(ℝ,E (p+1) × E (q+1)) ∞ (cap (p := p) (q := q) d) := by
  have : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨finrank_euclideanSpace_fin⟩
  have hu : ContMDiff (Model p q) (𝓡 (p+1)) ∞ (fun z : Patch p q => z.1.val) :=
    (contMDiff_coe_sphere (E := E (p+1)) (n := p)).comp contMDiff_fst
  have hh : ContDiff ℝ ∞ (fun w : E (q+1) => Real.sqrt (‖compress q d w‖^2+d)) :=
    (((compress_smooth q d).norm_sq ℝ).add contDiff_const).sqrt
      (fun _ => ne_of_gt (by positivity))
  exact ((hh.contMDiff.comp contMDiff_snd).smul hu).prodMk_space
    ((compress_smooth q d).contMDiff.comp contMDiff_snd)

lemma readCap_smooth {v : E (p+1) × E (q+1)} (hd : 0 < d)
    (hh : height v = -d) (hw : width v < d^2) :
    ContMDiffAt 𝓘(ℝ,E (p+1) × E (q+1)) (Model p q) ∞ (readCap d) v := by
  obtain ⟨hn,hb,_⟩ := cap_properties hd hh hw
  exact ((unit_smooth hn).comp v contDiffAt_fst.contMDiffAt).prodMk
    ((decompress_smooth d hb).contMDiffAt.comp v contDiffAt_snd.contMDiffAt)

end TwoLink.External.Morse.Hyperbola
