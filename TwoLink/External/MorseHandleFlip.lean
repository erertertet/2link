module

public import TwoLink.External.MorseHandleCap

/-!
# Identification of the two punctured faces

The hyperbolic shift from height -d to height d exchanges the two
radii. In the parametrizations by entire tubes this is exactly the
polar transition of surgery.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Hyperbola

open Set Filter Metric SurgerySpace
open scoped ContDiff Topology

variable {p q : ℕ} {d : ℝ}

def freeRadius (d r : ℝ) := limit d * (Real.sqrt (1+r^2))⁻¹ * r

lemma compress_radial (hd : 0 < d) {r : ℝ} (hr : 0 < r) (x : Sphere p) :
    compress p d (r • x.val) = freeRadius d r • x.val := by
  have hs : ‖r • x.val‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere x,mul_one]
  rw [compress,OpenPartialHomeomorph.univBall,dite_eq_left (limit_pos hd)]
  change (limit d • ((Real.sqrt (1+‖r • x.val‖^2))⁻¹ • r • x.val) + 0) = _
  rw [hs,add_zero,smul_smul,smul_smul,freeRadius]

lemma free_pos (hd : 0 < d) {r : ℝ} (hr : 0 < r) : 0 < freeRadius d r :=
  mul_pos (mul_pos (limit_pos hd) (inv_pos.mpr (by positivity))) hr

lemma cap_radial (hd : 0 < d) {r : ℝ} (hr : 0 < r) (x : Sphere p) (y : Sphere q) :
    cap d (x,r • y.val) = (Real.sqrt ((freeRadius d r)^2 + d) • x.val,freeRadius d r • y.val) := by
  simp only [cap,compress_radial hd hr,norm_smul,Real.norm_eq_abs,abs_of_pos (free_pos hd hr),
    norm_eq_of_mem_sphere y,mul_one]

lemma radius_norm {u : E (p+1)} {v : E (q+1)} :
    radius (height (u,v)) (width (u,v)) = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v),← base_radius (u,v)]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm

lemma change_radius {u : E (p+1)} {v : E (q+1)} (hh : height (u,v) = -d) :
    scale (u,v) (2*d) = ‖u‖/‖v‖ := by
  have he : height (u,v) + 2*d = height (v,u) := by
    simp only [height] at *
    linarith
  have hw : width (u,v) = width (v,u) := mul_comm _ _
  rw [scale,he,radius_norm,hw,radius_norm]

lemma cap_flip (hd : 0 < d) {z : Patch p q} (hz : z.2 ≠ 0) :
    0 < width (cap d z) ∧ slide (cap d z) (2*d) = (cap d (flip z)).swap := by
  let x := z.1
  let y := unit z.2
  let r := ‖z.2‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hy : r • y.val = z.2 := by
    rw [show y.val = _ from unit_val hz,smul_inv_smul₀ hr.ne']
  have he : z = (x,r • y.val) := Prod.ext rfl hy.symm
  have hf : flip z = (y,r • x.val) := rfl
  have h₁ : 0 < freeRadius d r := free_pos hd hr
  have h₂ : 0 < Real.sqrt ((freeRadius d r)^2 + d) := by positivity
  have ha := change_radius (u := (cap d z).1) (v := (cap d z).2) (cap_height hd z)
  change scale (cap d z) (2*d) = _ at ha
  rw [slide,ha,hf,he,cap_radial hd hr,cap_radial hd hr]
  simp only [width,norm_smul,Real.norm_eq_abs,abs_of_pos h₁,abs_of_pos h₂,
    norm_eq_of_mem_sphere x,norm_eq_of_mem_sphere y,mul_one,inv_div,smul_smul,
    div_mul_cancel₀ _ h₁.ne',div_mul_cancel₀ _ h₂.ne']
  exact ⟨by positivity,rfl⟩

lemma cap_flip_reverse (hd : 0 < d) {z : Patch p q} (hz : z.2 ≠ 0) :
    0 < width (cap d z).swap ∧ slide (cap d z).swap (-(2*d)) = cap d (flip z) := by
  obtain ⟨hw,he⟩ := cap_flip hd (flip_nonzero hz)
  rw [flip_flip hz] at he
  rw [← he,slide_width hw,slide_add hw,add_neg_cancel,slide_zero hw]
  exact ⟨hw,rfl⟩

end TwoLink.External.Morse.Hyperbola
