module

public import TwoLink.External.MorseBallCenter
public import TwoLink.External.MorseBallProfile

/-!
# The first regular level around a minimum

We choose a radius so small that the entire sublevel set is contained
in the Morse chart. Its upper level is a parametrized round sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height}
open SurgerySpace

variable {P : H.Center}

structure Start (P : H.Center) where
  R : Profile (H.f P.x)
  s : ℝ
  pos : 0 < s
  lt : s < 1
  cut : s < R.cut
  inside : ∀ v, ‖v‖ ≤ R.scale*s → v ∈ P.target
  covers : ∀ y, H.f y ≤ R.g s → y ∈ P.source

namespace Start

lemma exists_start (P : H.Center) : Nonempty (Start P) := by
  obtain ⟨R⟩ := Profile.exists_profile (H.pos _) P.less
  obtain ⟨d,hd,hm⟩ := Metric.mem_nhds_iff.mp (P.open_target.mem_nhds P.zero_mem)
  have he : ∀ᶠ r in 𝓝 (0:ℝ), R.scale*r < d ∧ ∀ y, H.f y ≤ R.g r → y ∈ P.source := by
    have h₁ : Continuous (fun r : ℝ => R.scale*r) := continuous_const.mul continuous_id
    apply Eventually.and ((h₁.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using hd : R.scale*0 < d)))
    have h₂ := R.smooth.continuous.tendsto 0
    rw [R.zero] at h₂
    exact h₂.eventually P.low
  obtain ⟨s,h₀,h₁,h₂,h₃,h₄⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from
    self_mem_nhdsWithin).and (Eventually.filter_mono nhdsWithin_le_nhds
      ((gt_mem_nhds one_pos).and ((gt_mem_nhds R.small).and he)))).exists
  exact ⟨⟨R,s,h₀,h₁,h₂,fun v hv => hm (mem_ball_zero_iff.mpr (hv.trans_lt h₃)),h₄⟩⟩

variable (S : Start P)

def a := S.R.g S.s

def r := S.R.scale * S.s

lemma r_pos : 0 < S.r := mul_pos S.R.pos S.pos

lemma eq_a : S.a = H.f P.x + S.r^2 := S.R.near _ S.cut

lemma gap : H.f P.x < S.a := by rw [S.eq_a]; exact lt_add_of_pos_right _ (sq_pos_of_pos S.r_pos)

lemma below : S.a < 1 := by
  simpa only [a,S.R.one] using S.R.strict (show S.s ∈ Icc 0 1 from ⟨S.pos.le,S.lt.le⟩)
    (right_mem_Icc.mpr zero_le_one) S.lt

def start (w : Sphere 2) := P.draw (S.r • w.val)

def angle (y : B.X) : Sphere 2 := unit (P.read y)

lemma norm_r (w : Sphere 2) {r : ℝ} (hr : 0 ≤ r) : ‖r • w.val‖ = r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,norm_eq_of_mem_sphere w,mul_one]

lemma start_target (w : Sphere 2) : S.r • w.val ∈ P.target :=
  S.inside _ (norm_r w S.r_pos.le).le

lemma start_smooth : ContMDiff (𝓡 2) (𝓡 3) ∞ S.start := by
  have : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  intro w
  exact (P.draw_smooth _ (S.start_target w)).comp w
    ((show ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun _ => S.r) w from contMDiffAt_const).smul
      ((contMDiff_coe_sphere (E := E (2+1)) (n := 2)) w))

lemma start_height (w : Sphere 2) : H.f (S.start w) = S.a := by
  rw [start,P.inv_formula (S.start_target w),norm_r _ S.r_pos.le,S.eq_a]

lemma angle_start (w : Sphere 2) : angle (P := P) (S.start w) = w := by
  rw [angle,start,P.right _ (S.start_target w),unit_smul _ S.r_pos]

lemma read_norm {y : B.X} (hy : H.f y = S.a) : ‖P.read y‖ = S.r := by
  have he := P.formula y (S.covers _ hy.le)
  rw [hy,S.eq_a] at he
  exact (sq_eq_sq₀ (norm_nonneg _) S.r_pos.le).mp (add_left_cancel he.symm)

lemma start_angle {y : B.X} (hy : H.f y = S.a) : S.start (angle (P := P) y) = y := by
  have hn := S.read_norm hy
  have hv := norm_pos_iff.mp (hn.symm ▸ S.r_pos : 0 < ‖P.read y‖)
  rw [start,angle,unit_val hv,hn,smul_inv_smul₀ S.r_pos.ne',P.left _ (S.covers _ hy.le)]

lemma regular {y : B.X} (hs : y ∈ P.source) (hl : H.f P.x < H.f y) :
    P.read y ≠ 0 := by
  intro h
  rw [P.formula _ hs,h] at hl
  simp at hl

lemma angle_smooth {y : B.X} (hs : y ∈ P.source) (hl : H.f P.x < H.f y) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (angle (P := P)) y :=
  (unit_smooth (regular hs hl)).comp y (P.read_smooth _ hs)

lemma angle_smooth_at {y : B.X} (hy : H.f y = S.a) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (angle (P := P)) y :=
  angle_smooth (S.covers _ hy.le) (hy.symm ▸ S.gap)

end Start
end TwoLink.External.FibreBody.Height
