module

public import TwoLink.External.MorseCancelMix

/-!
# Separating the value ranges in the cancelling strip

The two axes of a cancelling pair are assigned affine heights in two
disjoint subintervals of (a,b). A third profile increases past both and
coincides with the original height near b.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function

structure Window (u a b v : ℝ) where
  ua : u < a
  ab : a < b
  bv : b < v
  p : ℝ
  pos : 0 < p
  gap : b = a+12*p
  first : Ramp a (a+p)
  middle : Ramp a b
  last : Ramp (a+10*p) b

namespace Window

variable {u a b v : ℝ}

theorem make (hu : u < a) (h : a < b) (hv : b < v) : Nonempty (Window u a b v) := by
  let p := (b-a)/12
  have hp : 0 < p := by dsimp [p]; linarith
  have hg : b = a+12*p := by dsimp [p]; ring
  obtain ⟨R⟩ := Ramp.exists_ramp (show a < a+p by linarith)
  obtain ⟨S⟩ := Ramp.exists_ramp h
  obtain ⟨T⟩ := Ramp.exists_ramp (show a+10*p < b by linarith)
  exact ⟨⟨hu,h,hv,p,hp,hg,R,S,T⟩⟩

variable (W : Window u a b v) {t z : ℝ}

def k := W.p / (4*(v-u)+1)

lemma k_pos : 0 < W.k :=
  div_pos W.pos (by linarith [W.ua,W.ab,W.bv])

lemma small (hz : z^2 ≤ 4*(v-u)) : |z| < 4*(v-u)+1 := by
  have h := sq_nonneg (|z|-1)
  nlinarith [sq_abs z]

lemma bound (hz : |z| < 4*(v-u)+1) : |W.k*z| < W.p := by
  have hp : 0 < 4*(v-u)+1 := by linarith [W.ua,W.ab,W.bv]
  rw [abs_mul,abs_of_pos W.k_pos]
  exact (mul_lt_mul_of_pos_left hz W.k_pos).trans_eq (div_mul_cancel₀ _ hp.ne')

def lowAxis (s : ℝ) := a+6*W.p-W.k*s
def highAxis (s : ℝ) := a+3*W.p+W.k*s
def base (t : ℝ) := a+9*W.p+W.k*(t-a)
def profile (t : ℝ) := mix (W.last.w t) (W.base t) t

lemma low_bound (hz : z^2 ≤ 4*(v-u)) :
    W.lowAxis z ∈ Ioo (a+5*W.p) (a+7*W.p) := by
  obtain ⟨h,h'⟩ := abs_lt.mp (W.bound (small hz))
  unfold lowAxis
  constructor <;> linarith

lemma high_bound (hz : z^2 ≤ 4*(v-u)) :
    W.highAxis z ∈ Ioo (a+2*W.p) (a+4*W.p) := by
  obtain ⟨h,h'⟩ := abs_lt.mp (W.bound (small hz))
  unfold highAxis
  constructor <;> linarith

lemma base_bound (ht : t ∈ Icc u v) :
    W.base t ∈ Ioo (a+8*W.p) (a+10*W.p) := by
  have hl : |t-a| < 4*(v-u)+1 := by
    rw [abs_lt]
    constructor <;> linarith [W.ua,W.ab,W.bv,ht.1,ht.2]
  obtain ⟨h,h'⟩ := abs_lt.mp (W.bound hl)
  unfold base
  constructor <;> linarith

lemma profile_bound (ht : t ∈ Icc u b) :
    W.profile t ∈ Icc (a+8*W.p) b := by
  obtain ⟨h,h'⟩ := W.base_bound (show t ∈ Icc u v from ⟨ht.1,ht.2.trans W.bv.le⟩)
  have hm : W.base t ∈ Icc (a+8*W.p) b := ⟨h.le,by linarith [W.gap,W.pos]⟩
  rcases le_or_gt t (a+10*W.p) with hl|hl
  · rw [profile,(W.last.left t hl).self_of_nhds,mix_left]
    exact hm
  exact mix_range (W.last.bound _) hm ⟨by linarith [W.pos],ht.2⟩

lemma high_range (hz : z^2 ≤ 4*(v-u)) : W.highAxis z ∈ Icc a b := by
  obtain ⟨h,h'⟩ := W.high_bound hz
  constructor <;> linarith [W.pos,W.gap]

lemma low_range (hz : z^2 ≤ 4*(v-u)) : W.lowAxis z ∈ Icc a b := by
  obtain ⟨h,h'⟩ := W.low_bound hz
  constructor <;> linarith [W.pos,W.gap]

lemma profile_range (ht : t ∈ Icc u b) : W.profile t ∈ Icc a b := by
  obtain ⟨h,h'⟩ := W.profile_bound ht
  exact ⟨by linarith [W.pos],h'⟩

lemma profile_far : ∀ᶠ t in 𝓝 b, W.profile t = t := by
  filter_upwards [W.last.right _ le_rfl] with t ht
  rw [profile,ht,mix_right]

lemma profile_smooth : ContDiff ℝ ∞ W.profile := by
  have hb : ContDiff ℝ ∞ W.base := contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (contDiff_const.sub W.last.smooth).mul hb |>.add (W.last.smooth.mul contDiff_id)

lemma profile_deriv : HasDerivAt W.profile (deriv W.profile t) t :=
  (W.profile_smooth.differentiable (by simp) _).hasDerivAt

lemma profile_pos (ht : t ∈ Icc u b) : 0 < deriv W.profile t := by
  have hb : HasDerivAt W.base W.k t := by
    convert! ((((hasDerivAt_id' t).sub_const a).const_mul W.k).const_add (a+9*W.p)) using 1
    simp
  have hd := mix_deriv (W.last.hd t) hb (hasDerivAt_id' t)
  rw [show deriv W.profile t = _ from hd.deriv]
  exact add_pos_of_pos_of_nonneg (mix_pos (W.last.bound _) W.k_pos one_pos)
    (W.last.rise_nonneg fun h _ => sub_nonneg.mpr
      ((W.base_bound ⟨ht.1,ht.2.trans W.bv.le⟩).2.trans h).le)

lemma high_smooth : ContDiff ℝ ∞ W.highAxis :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

lemma low_smooth : ContDiff ℝ ∞ W.lowAxis :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

lemma high_deriv (z : ℝ) : HasDerivAt W.highAxis W.k z := by
  convert! (((hasDerivAt_id' z).const_mul W.k).const_add (a+3*W.p)) using 1
  simp

lemma low_deriv (z : ℝ) : HasDerivAt W.lowAxis (-W.k) z := by
  convert! (((hasDerivAt_id' z).const_mul W.k).const_sub (a+6*W.p)) using 1
  simp

end Window
end TwoLink.External.Morse.Cancellation
