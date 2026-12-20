module

public import TwoLink.External.RoundBand
public import TwoLink.External.LevelMove

/-!
# Disk radii on the two polar slices of the rounded handle
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace Round
open scoped Topology Manifold ContDiff Real

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma small_disk {δ : ℝ} (hδ : 0 < δ) {F : E 2 → Prop} (hf : ∀ᶠ w in 𝓝 0, F w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Ioo 0 ε, ∃ t : ℝ, 0 < t ∧ Round.r t < 2 ∧
      Round.r t = 1/2+d/δ ∧ coeff δ*t = √d ∧ ∀ a : Sphere 1, F (t • a.val) := by
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp (hf.and quadratic)
  let s (d : ℝ) := √d / coeff δ
  have hp := coeff_pos hδ
  have hs : Continuous s := Real.continuous_sqrt.div_const _
  have h₀ : s 0 < min η 2 := by simp [s,hη]
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (hs.continuousAt.eventually (gt_mem_nhds h₀))
  refine ⟨ε,hε,?_⟩
  intro d hd
  let t := s d
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hd.1) hp
  have hu : t < min η 2 := he (show dist d 0 < ε by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hd.1];exact hd.2)
  have hn (a : Sphere 1) : ‖t • a.val‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,norm_eq_of_mem_sphere a,mul_one]
  have h (a : Sphere 1) := hh (show dist (t • a.val) 0 < η by
    rw [dist_zero_right,hn]; exact (lt_min_iff.mp hu).1)
  have hc : coeff δ*t = √d := mul_div_cancel₀ _ hp.ne'
  refine ⟨t,ht,high ht.le (lt_min_iff.mp hu).2,?_,hc,fun a => (h a).1⟩
  have hq := (h north).2
  rw [radius,hn] at hq
  rw [hq]
  congr 1
  apply (eq_div_iff hδ.ne').mpr
  calc
    _ = (coeff δ*t)^2 := by rw [coeff,mul_pow,mul_pow,Real.sq_sqrt hδ.le];ring
    _ = d := by rw [hc,Real.sq_sqrt hd.1.le]

lemma pole_map (a k : Sphere 1) (hk : Round.u k = 0) {s : ℝ} (hs : |s| ≤ 3) :
    T.site.t.map (a,s • k.val) = T.W.move (T.Z.core a,s*Round.v k) := by
  change P.collar Y (T.place (a,s • k.val)) = _
  rw [T.place_eq,Window.move]
  have he : Spin.plane (s • k.val) = (s:ℂ) * Spin.unit k := by rw [map_smul];rfl
  simp only [he,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  rw [show (Spin.unit k).re = 0 from hk,mul_zero,mul_zero]
  have hb : |s*(Spin.unit k).im| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Round.v_le k)).trans hs
  rw [T.time_near hb]
  rfl

lemma pole_move (a k : Sphere 1) (h : Round.u k = 0) {t : ℝ} (ht : 0 < t)
    (hs : Round.r t < 2) :
    T.site.t.insert (k,t • a.val) =
      T.roundBand.e (T.W.move (T.Z.core a,Round.r t * Round.v k)) := by
  have hn : |Round.r t| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [low ht.le]
  rw [← T.pole_map a k h hn,T.roundBand_pole a k h ht hs]

end TwoLink.External.FibreBody.Height.Horizontal
