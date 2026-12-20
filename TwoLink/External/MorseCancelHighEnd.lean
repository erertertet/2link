module

public import TwoLink.External.MorseCancelHigh
public import TwoLink.External.MorseCancelCollar

/-!
# Regularity on the full upper stage and the outgoing collar
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable (D : Stage f 1 2) {δ : ℝ} {z : X}

variable {u : ℝ} (W : Window u a (f D.x-D.d) (f D.x+D.d)) (p : Sphere 0)

omit [IsManifold (𝓡 3) ∞ X] in
lemma high_unchanged [T2Space X] (hp : 0 < δ) (hd : 8*δ ≤ D.d)
    (hz : f z = f D.x+D.d) :
    D.alter (W.upper p δ) =ᶠ[𝓝 z] f := by
  by_cases hm : z ∈ D.box
  · have hs := D.box_source hm
    have hh := D.chart_height hs
    rw [height,hz] at hh
    have h : 2*δ < ‖(D.chart z).2‖^2 := by linarith [sq_nonneg ‖(D.chart z).1‖]
    have hc := ((contDiff_snd.norm_sq ℝ).contDiffAt.contMDiffAt.comp z
      (D.chart_smooth hs)).continuousAt
    filter_upwards [D.chart.open_source.eventually_mem hs,hc.eventually (lt_mem_nhds h)]
      with y hy ht
    rw [alter,ite_eq_left hy,W.upper_eq p hp (le_of_lt ht),D.chart_height hy,add_sub_cancel]
  exact D.alter_off _ hm (by rw [hz,add_sub_cancel_left,abs_of_pos D.positive])
    (fun _ => W.upper_out p D.positive hp hd)

theorem high_panel [T2Space X] (hp : 0 < δ) (hd : 8*δ ≤ D.d)
    (hr : ∀ y, f y ∈ Icc (f D.x-D.d) (f D.x+D.d) → Critical 3 f y → y = D.x) :
    ∃ K : Panel f (f D.x-D.d) (f D.x+D.d) u (f D.x+D.d),
      K.g = D.alter (W.upper p δ) ∧ (∀ z, f z = f D.x+D.d → K.g =ᶠ[𝓝 z] f) := by
  obtain ⟨K,hK⟩ := D.panel (W.upper p δ) (W.ua.trans W.ab).le le_rfl hr
    (fun _ => W.upper_out p D.positive hp hd)
    (fun _ hz hh => ⟨(W.upper_smooth p _).contDiffAt,W.upper_slope p D.positive hp hz hh,
      W.upper_range p D.positive hz hh⟩)
  exact ⟨K,hK,fun z hz => by rw [hK]; exact D.high_unchanged W p hp hd hz⟩

omit [IsManifold (𝓡 3) ∞ X] in
lemma bottom_sign (hs : z ∈ D.chart.source) (he : f z = f D.x-D.d) :
    (axial p (D.chart z).1)^2 = D.d+‖(D.chart z).2‖^2 := by
  have hh := D.chart_height hs
  rw [height,he] at hh
  rw [axial_one_sq]
  linarith

omit [IsManifold (𝓡 3) ∞ X] in
lemma bottom_abs (hs : z ∈ D.chart.source) (he : f z = f D.x-D.d) :
    |axial p (D.chart z).1| = Real.sqrt (D.d+‖(D.chart z).2‖^2) := by
  rw [← D.bottom_sign p hs he,Real.sqrt_sq_eq_abs]

omit [IsManifold (𝓡 3) ∞ X] in
lemma bottom_ne (hs : z ∈ D.chart.source) (he : f z = f D.x-D.d) :
    axial p (D.chart z).1 ≠ 0 := by
  intro h
  have hh := D.bottom_sign p hs he
  rw [h] at hh
  linarith [D.positive,sq_nonneg ‖(D.chart z).2‖]

omit [IsManifold (𝓡 3) ∞ X] in
lemma sign_radial {r : ℝ} {s : E 1} (hs : s ≠ 0) :
    axial p (Axis.radial s r) =
      (if 0 < axial p s then 1 else -1) * Real.sqrt (‖s‖^2+r) := by
  have he : |axial p s| = ‖s‖ :=
    (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs,axial_one_sq])
  rw [Axis.radial,axial_smul,div_mul_eq_mul_div]
  split
  · next h =>
      rw [abs_of_pos h] at he
      rw [he,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hs),one_mul]
  next h =>
    rw [abs_of_nonpos (le_of_not_gt h)] at he
    rw [show axial p s = -‖s‖ by linarith,mul_neg,neg_div,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hs),neg_one_mul]

end Stage
end TwoLink.External.Morse
