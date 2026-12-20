module

public import TwoLink.External.MorseNormal
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The hyperbolic height shift of a Morse handle

Use squared norm difference as the height and the product of squared
norms as the transverse coordinate. Positive transverse coordinate
excludes both axes. The positive radius is then a smooth function
of the height and the transverse coordinate.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Hyperbola

open scoped ContDiff Topology
open Set Filter

def radius (h w : ℝ) := Real.sqrt ((h + Real.sqrt (h^2 + 4*w))/2)

lemma radicand_pos (h : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < (h + Real.sqrt (h^2 + 4*w))/2 := by
  have hn : 0 ≤ h^2 + 4*w := by positivity
  have hl : -h < Real.sqrt (h^2 + 4*w) := by
    nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (h^2 + 4*w)]
  linarith

lemma radius_pos (h : ℝ) {w : ℝ} (hw : 0 < w) : 0 < radius h w :=
  Real.sqrt_pos_of_pos (radicand_pos h hw)

lemma radius_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    radius (b-a) (a*b) ^ 2 = b := by
  have hs : (b-a)^2 + 4*(a*b) = (a+b)^2 := by ring
  unfold radius
  rw [hs,Real.sqrt_sq (add_nonneg ha hb),show (b-a+(a+b))/2 = b by ring,Real.sq_sqrt hb]

lemma radius_quad (h : ℝ) {w : ℝ} (hw : 0 < w) :
    (radius h w)^2 * ((radius h w)^2 - h) = w := by
  unfold radius
  rw [Real.sq_sqrt (radicand_pos h hw).le]
  nlinarith [Real.sq_sqrt (show 0 ≤ h^2 + 4*w by positivity)]

lemma radius_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
    {h w : D → ℝ} (hh : ContDiffAt ℝ ∞ h x) (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x) :
    ContDiffAt ℝ ∞ (fun z => radius (h z) (w z)) x := by
  have hc : ContDiffAt ℝ ∞ (fun z => h z ^ 2 + 4 * w z) x :=
    (hh.pow 2).add (contDiffAt_const.mul hw)
  have hn : 0 < h x ^ 2 + 4 * w x := by positivity
  exact ((hh.add (hc.sqrt hn.ne')).div_const 2).sqrt (radicand_pos _ hp).ne'

variable {k l : ℕ} {z : E k × E l}

def height (z : E k × E l) := ‖z.2‖^2 - ‖z.1‖^2

def width (z : E k × E l) := ‖z.1‖^2 * ‖z.2‖^2

lemma height_smooth : ContDiff ℝ ∞ (height (k := k) (l := l)) :=
  (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)

lemma width_smooth : ContDiff ℝ ∞ (width (k := k) (l := l)) :=
  (contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)

lemma base_radius (z : E k × E l) : radius (height z) (width z)^2 = ‖z.2‖^2 :=
  radius_eq _ _ (sq_nonneg _) (sq_nonneg _)

def scale (z : E k × E l) (t : ℝ) :=
  radius (height z + t) (width z) / radius (height z) (width z)

def slide (z : E k × E l) (t : ℝ) := ((scale z t)⁻¹ • z.1,scale z t • z.2)

lemma scale_pos (hw : 0 < width z) (t : ℝ) : 0 < scale z t :=
  div_pos (radius_pos _ hw) (radius_pos _ hw)

lemma slide_zero (hw : 0 < width z) : slide z 0 = z := by
  simp [slide,scale,div_self (radius_pos (height z) hw).ne']

lemma slide_width (hw : 0 < width z) (t : ℝ) : width (slide z t) = width z := by
  have hp := scale_pos hw t
  simp only [slide,width,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
    abs_of_pos (inv_pos.mpr hp)]
  field_simp

lemma slide_second (hw : 0 < width z) (t : ℝ) :
    ‖(slide z t).2‖^2 = radius (height z + t) (width z)^2 := by
  change ‖scale z t • z.2‖ ^ 2 = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos hw t),mul_pow,← base_radius z,scale]
  have hp := radius_pos (height z) hw
  field_simp

lemma slide_height (hw : 0 < width z) (t : ℝ) :
    height (slide z t) = height z + t := by
  have hp := radius_pos (height z+t) hw
  have he := slide_width hw t
  rw [width,slide_second hw t] at he
  rw [height,slide_second hw t]
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  nlinarith only [radius_quad (height z+t) hw,he]

lemma slide_add (hw : 0 < width z) (t s : ℝ) :
    slide (slide z t) s = slide z (t+s) := by
  have he : scale (slide z t) s * scale z t = scale z (t+s) := by
    unfold scale
    rw [slide_height hw t,slide_width hw t,← add_assoc]
    exact div_mul_div_cancel₀ (radius_pos (height z+t) hw).ne'
  change ((scale (slide z t) s)⁻¹ • (scale z t)⁻¹ • z.1,
    scale (slide z t) s • scale z t • z.2) = _
  rw [smul_smul,smul_smul,← mul_inv,he]
  rfl

lemma slide_smooth {q : (E k × E l) × ℝ} (hw : 0 < width q.1) :
    ContDiffAt ℝ ∞ (fun z : (E k × E l) × ℝ => slide z.1 z.2) q := by
  have hh := (height_smooth.comp (contDiff_fst (E := E k × E l) (F := ℝ))).contDiffAt (x := q)
  have hu := (width_smooth.comp (contDiff_fst (E := E k × E l) (F := ℝ))).contDiffAt (x := q)
  have hs : ContDiffAt ℝ ∞ (fun z : (E k × E l) × ℝ => scale z.1 z.2) q :=
    (radius_smooth (hh.add contDiffAt_snd) hu hw).div (radius_smooth hh hu hw)
      (radius_pos _ hw).ne'
  exact ((hs.inv (scale_pos hw _).ne').smul contDiffAt_fst.fst).prodMk
    (hs.smul contDiffAt_fst.snd)

end TwoLink.External.Morse.Hyperbola
