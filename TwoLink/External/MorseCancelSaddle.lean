module

public import TwoLink.External.MorseCancelBearing
public import TwoLink.External.MorseCancelSpan
public import TwoLink.External.MorseCancelLocal

/-!
# A deformation of an index-one saddle

At the center of each positive disk, replace the old height by an affine
coordinate along the selected pole. Near the rim use the squared distance
to the other curve instead of angular latitude. The two choices have
derivatives of the same sign along outward angular motions.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold

abbrev Seat := E 1 × E 2

variable {α d β e δ : ℝ}

structure Saddle (α d β e δ : ℝ) where
  S : Span α d β e
  B : Bearing δ
  J : Ramp 0 d
  pos : 0 < δ
  size : 16*δ ≤ d
  small : 4*δ ≤ 1

namespace Saddle

variable (F : Saddle α d β e δ) {x : E 1} {y : E 2}
  {q : Sphere 1} {r t : ℝ} {z : Seat}

def old (α : ℝ) (z : Seat) := α+height z

def stopX (δ : ℝ) (z : Seat) := fade δ (‖z.1‖^2)

def axis (z : Seat) := F.S.tip (axial (F.B.center z.1) z.2)

def edge (t r v : ℝ) :=
  mix (fade δ v) (F.S.hill t) (F.S.tip (r*(1-v)))

def innerPart (z : Seat) :=
  mix (F.J.w (‖z.2‖^2)) (F.axis z)
    (F.edge (old α z) ‖z.2‖ (F.B.sq z.1 (unit z.2)))

def model (z : Seat) := mix (stopX δ z) (old α z) (F.innerPart z)

lemma old_smooth (α : ℝ) : ContDiff ℝ ∞ (old α) := contDiff_const.add height_smooth

lemma stopX_smooth (δ : ℝ) : ContDiff ℝ ∞ (stopX δ) :=
  (fade_smooth _).comp (contDiff_fst.norm_sq ℝ)

lemma model_off (h : 2*δ ≤ ‖z.1‖^2) : F.model z = old α z := by
  rw [model,stopX,fade_big F.pos h,mix_left]

lemma model_germ (h : 2*δ < ‖z.1‖^2) : F.model =ᶠ[𝓝 z] old α :=
  ((show Continuous (fun z : Seat => ‖z.1‖^2) by fun_prop).continuousAt.eventually (lt_mem_nhds h)).mono
    (fun _ ht => F.model_off (le_of_lt ht))

lemma off_box (hh : |height z| ≤ 2*d) (hw : d^2 < width z) :
    F.model z = α+height z := by
  apply F.model_off
  by_contra! ht
  rw [height,abs_le] at hh
  rw [width] at hw
  have hx : ‖z.1‖^2 ≤ d/4 := by linarith [F.size,F.pos]
  have hy : ‖z.2‖^2 ≤ 3*d := by linarith [hh.2,F.S.d_pos]
  nlinarith [mul_le_mul hx hy (sq_nonneg _) (by linarith [F.S.d_pos])]

lemma along_axis (x : E 1) : F.innerPart =ᶠ[𝓝 (x,0)] F.axis := by
  have ht : Tendsto (fun z : Seat => ‖z.2‖^2) (𝓝 (x,0)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : Seat => ‖z.2‖^2) (x,0) := by fun_prop
    simpa using hc.tendsto
  filter_upwards [ht.eventually (F.J.left 0 le_rfl)] with z hz
  rw [innerPart,hz,mix_left]

lemma on_axis (x : E 1) : F.innerPart (x,0) = F.axis (x,0) :=
  (F.along_axis x).self_of_nhds

lemma axis_smooth (h : ‖z.1‖^2 < 4*δ) : ContDiffAt ℝ ∞ F.axis z := by
  have hp := ((sphere_val_smooth _ _).comp _ (F.B.center_smooth z.1 h)).contDiffAt
  exact F.S.tip_smooth.contDiffAt.comp z (contDiffAt_snd.inner ℝ (hp.comp z contDiffAt_fst))

lemma part_smooth (h : ‖z.1‖^2 < 4*δ) : ContDiffAt ℝ ∞ F.innerPart z := by
  by_cases hz : z.2 = 0
  · exact (F.axis_smooth h).congr_of_eventuallyEq (by
      have hh := F.along_axis z.1
      rwa [← hz,Prod.mk.eta] at hh)
  have hs := ((F.B.sq_smooth z.1 h (unit z.2)).comp z
    (f := fun z : Seat => (z.1,unit z.2))
    (contDiffAt_fst.contMDiffAt.prodMk ((unit_smooth hz).comp z
      contDiffAt_snd.contMDiffAt))).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun z : Seat => ‖z.2‖) z := (contDiffAt_norm ℝ hz).comp z (f := Prod.snd) contDiffAt_snd
  have hh := F.S.hill_smooth.contDiffAt.comp z (old_smooth α).contDiffAt
  have ht := F.S.tip_smooth.contDiffAt.comp z
    (hr.mul ((contDiffAt_const (c := (1:ℝ))).sub hs))
  have hf := (fade_smooth δ).contDiffAt.comp z hs
  have hi := ((contDiffAt_const (c := (1:ℝ))).sub hf).mul hh |>.add (hf.mul ht)
  have hj := F.J.smooth.contDiffAt.comp z (contDiff_snd.norm_sq ℝ).contDiffAt
  exact (((contDiffAt_const (c := (1:ℝ))).sub hj).mul (F.axis_smooth h)).add (hj.mul hi)

lemma model_smooth : ContDiff ℝ ∞ F.model := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases le_or_gt (‖z.1‖^2) (2*δ) with h|h
  · have ha := (stopX_smooth δ).contDiffAt (x := z)
    have hi := F.part_smooth (z := z) (by linarith [F.pos])
    exact ((contDiffAt_const.sub ha).mul (old_smooth α).contDiffAt).add (ha.mul hi)
  exact (old_smooth α).contDiffAt.congr_of_eventuallyEq (F.model_germ h)

end Saddle
end TwoLink.External.Morse.Cancellation
