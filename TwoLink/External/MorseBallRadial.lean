module

public import TwoLink.External.MorseBallStrip

/-!
# Radial parametrization of the entire compact domain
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
open Start

variable {S : Start P} {C : B.Collar}
namespace Strip

variable (T : Strip S C) {x y : E 3}

def fill (x : E 3) :=
  if ‖x‖ < S.s then P.draw (S.R.scale • x) else T.path ‖x‖ (unit x)

lemma central_mem (hx : ‖x‖ ≤ S.s) : S.R.scale • x ∈ P.target := by
  apply S.inside
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos S.R.pos]
  exact mul_le_mul_of_nonneg_left hx S.R.pos.le

lemma central (hx : ‖x‖ < S.s) : T.fill x = P.draw (S.R.scale • x) := ite_eq_left hx

lemma shell (hx : S.s ≤ ‖x‖) : T.fill x = T.path ‖x‖ (unit x) := ite_eq_right hx.not_gt

lemma height {x : E 3} (hx : ‖x‖ ≤ 1) : H.f (T.fill x) = S.R.g ‖x‖ := by
  rcases lt_or_ge ‖x‖ S.s with h|h
  · rw [T.central h,P.inv_formula (central_mem h.le),norm_smul,Real.norm_eq_abs,
      abs_of_pos S.R.pos,S.R.near _ (h.trans S.cut)]
  rw [T.shell h,T.path_height ⟨h,hx⟩]

lemma ray_recover (hx : x ≠ 0) : ‖x‖ • (unit x : Sphere 2).val = x := by
  rw [unit_val hx,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

lemma inj : InjOn T.fill (closedBall 0 1) := by
  intro x hx y hy he
  rw [mem_closedBall_zero_iff] at hx hy
  have he' : ‖x‖ = ‖y‖ := S.R.strict.injOn ⟨norm_nonneg _,hx⟩ ⟨norm_nonneg _,hy⟩
    (by rw [← T.height hx,← T.height hy,he])
  rcases lt_or_ge ‖x‖ S.s with hl|hl
  · have hr := he'.symm.trans_lt hl
    rw [T.central hl,T.central hr] at he
    have hm := congrArg P.read he
    rw [P.right _ (central_mem hl.le),P.right _ (central_mem hr.le)] at hm
    exact smul_right_injective (E 3) S.R.pos.ne' hm
  have hr := hl.trans_eq he'
  rw [T.shell hl,T.shell hr,he'] at he
  have hm := congrArg (fun z => T.Q.back (z,S.R.g ‖y‖-S.a)) he
  rw [T.path_cancel ⟨hr,hy⟩,T.path_cancel ⟨hr,hy⟩] at hm
  have hw := congrArg (angle (P := P)) hm
  rw [S.angle_start,S.angle_start] at hw
  exact (ray_recover (norm_pos_iff.mp (S.pos.trans_le hl))).symm.trans
    ((by rw [he',hw] : ‖x‖ • (unit x : Sphere 2).val = ‖y‖ • (unit y : Sphere 2).val).trans
      (ray_recover (norm_pos_iff.mp (S.pos.trans_le hr))))

lemma central_onto {r : ℝ} (hp : 0 ≤ r) (hr : r < S.s) {z : B.X}
    (hz : H.f z = S.R.g r) : ∃ x : E 3, ‖x‖ = r ∧ T.fill x = z := by
  have hs := S.covers _ (hz.trans_le (S.R.strict.monotoneOn ⟨hp,hr.le.trans S.lt.le⟩
    ⟨S.pos.le,S.lt.le⟩ hr.le))
  rw [P.formula _ hs,S.R.near _ (hr.trans S.cut)] at hz
  have he := (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg S.R.pos.le hp)).mp (add_left_cancel hz)
  have hx : ‖S.R.scale⁻¹ • P.read z‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr S.R.pos),he,inv_mul_cancel_left₀
      S.R.pos.ne']
  exact ⟨_,hx,by rw [T.central (hx.trans_lt hr),smul_inv_smul₀ S.R.pos.ne',P.left _ hs]⟩

lemma image : T.fill '' closedBall 0 1 = B.K := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' := mem_closedBall_zero_iff.mp hx
    rw [H.mem,T.height hx']
    exact (S.R.strict.monotoneOn ⟨norm_nonneg _,hx'⟩ (right_mem_Icc.mpr zero_le_one)
      hx').trans_eq S.R.one
  intro hz
  obtain ⟨r,hr,h⟩ := S.R.onto ⟨P.minimum z,(H.mem _).mp hz⟩
  rcases lt_or_ge r S.s with hl|hl
  · obtain ⟨x,hx,he⟩ := T.central_onto hr.1 hl h.symm
    exact ⟨x,mem_closedBall_zero_iff.mpr (hx.trans_le hr.2),he⟩
  obtain ⟨w,hw⟩ := T.path_onto ⟨hl,hr.2⟩ h.symm
  have hn := norm_r w hr.1
  exact ⟨r • w.val,mem_closedBall_zero_iff.mpr (hn.trans_le hr.2),
    by rw [T.shell (hl.trans_eq hn.symm),hn,unit_smul _ (S.pos.trans_le hl),hw]⟩

lemma into : MapsTo T.fill (ball 0 1) (_root_.interior B.K) := by
  intro x hx
  have hh := mem_ball_zero_iff.mp hx
  rw [H.interior,T.height hh.le]
  exact (S.R.strict ⟨norm_nonneg _,hh.le⟩ (right_mem_Icc.mpr zero_le_one) hh).trans_eq S.R.one

lemma rim : ∀ᶠ r in 𝓝 (1:ℝ), ∀ w : Sphere 2, T.fill (r • w.val) = B.c (T.h w,1-r) := by
  have he : ∀ᶠ r in 𝓝 (1:ℝ), ∀ w ∈ (univ : Set (Sphere 2)), T.path r w = B.c (T.h w,1-r) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun w _ => T.end_near w
  filter_upwards [he,lt_mem_nhds S.lt] with r hr hl w
  have hp := S.pos.trans hl
  rw [T.shell (hl.le.trans_eq (norm_r w hp.le).symm),norm_r _ hp.le,unit_smul _ hp]
  exact hr w (mem_univ _)

lemma near_center (hx : ‖x‖ < S.s) :
    T.fill =ᶠ[𝓝 x] fun y => P.draw (S.R.scale • y) :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => T.central hy

lemma near_shell (hx : S.s ≤ ‖x‖) :
    T.fill =ᶠ[𝓝 x] fun y => T.path ‖y‖ (unit y) := by
  rcases hx.eq_or_lt with he|hl
  · have hn := norm_pos_iff.mp (S.pos.trans_eq he)
    have hc : ContinuousAt (fun z : E 3 => (‖z‖,(unit z : Sphere 2))) x :=
      continuous_norm.continuousAt.prodMk (unit_smooth hn).continuousAt
    have ht : Tendsto (fun z : E 3 => (‖z‖,(unit z : Sphere 2))) (𝓝 x) (𝓝 (S.s,unit x)) :=
      by rw [he]; exact hc.tendsto
    filter_upwards [ht.eventually (T.start_near _),eventually_ne_nhds hn] with y hy hn'
    rcases lt_or_ge ‖y‖ S.s with h|h
    · rw [T.central h,hy,mul_smul,ray_recover hn']
    exact T.shell h
  exact (continuous_norm.continuousAt.eventually (lt_mem_nhds hl)).mono fun _ hy =>
    T.shell (le_of_lt hy)

end Strip
end TwoLink.External.FibreBody.Height
