module

public import TwoLink.External.RoundProject

/-!
# Identifying the regular bands outside both new critical values

On the exterior the identification is the ordinary transfer. On either
polar ray the new disk coordinate is given by the inverse of the rounded
radius function.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Round
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

def backBand :
    Band 2 T.roundHeight.f H.f {t : ℝ | T.W.δ/2 < |t-c|} := by
  letI : Nonempty T.site.result.X := ⟨T.top⟩
  exact Band.of_map T.roundHeight.smooth.continuous H.smooth.continuous
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs)
    T.project_local (fun y _ => T.project_value y) T.project_inj T.project_full

def roundBand :
    Band 2 H.f T.roundHeight.f {t : ℝ | T.W.δ/2 < |t-c|} :=
  T.backBand.symm

lemma roundBand_back (y : T.site.result.X) : T.roundBand.e.symm y = T.project y := rfl

lemma roundBand_apply {x : B.X} (hx : T.W.δ/2 < |H.f x-c|) {y : T.site.result.X}
    (he : T.project y = x) : T.roundBand.e x = y := by
  have hy : y ∈ T.backBand.e.source := T.backBand.source y (by
    change T.W.δ/2 < |T.roundHeight.f y-c|
    rwa [← T.project_value,he])
  rw [← he]
  exact T.backBand.e.left_inv hy

lemma roundBand_far {x : B.X} (hx : T.W.δ < |H.f x-c|) :
    T.roundBand.e x = T.site.t.transfer x :=
  T.roundBand_apply (by linarith [T.W.pos]) (T.project_transfer (T.lift_far hx))

lemma pole_out (a k : Sphere 1) (h : Round.u k = 0) {r : ℝ} (hr : 0 < r)
    (hs : Round.r r < 2) :
    T.W.δ/2 < |H.f (T.site.t.map (a,Round.r r • k.val))-c| := by
  have h₁ : 1/2 < Round.r r :=
    Round.zero.symm.trans_lt (Round.mono (mem_Ici.mpr le_rfl) hr.le hr)
  have h₂ : 0 < Round.r r := by linarith
  have hn : ‖Round.r r • k.val‖ ≤ 3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h₂,norm_eq_of_mem_sphere k,mul_one]
    linarith
  have hv : |Round.v k| = 1 := by
    have h₃ := Round.v_sq h
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,h₃,one_pow]
  rw [T.near (a,Round.r r • k.val) hn,add_sub_cancel_left,abs_mul,abs_of_pos T.W.pos]
  change T.W.δ/2 < T.W.δ * |(Spin.plane (Round.r r • k.val)).im|
  rw [map_smul,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,abs_mul,abs_of_pos h₂]
  change T.W.δ/2 < T.W.δ * (Round.r r * |Round.v k|)
  rw [hv,mul_one]
  linarith [mul_lt_mul_of_pos_left h₁ T.W.pos]

lemma roundBand_pole (a k : Sphere 1) (h : Round.u k = 0) {r : ℝ} (hr : 0 < r)
    (hs : Round.r r < 2) :
    T.roundBand.e (T.site.t.map (a,Round.r r • k.val)) = T.site.t.insert (k,r • a.val) := by
  apply T.roundBand_apply (T.pole_out a k h hr hs)
  erw [T.project_insert,stretch_polar _ _ hr]

end TwoLink.External.FibreBody.Height.Horizontal
