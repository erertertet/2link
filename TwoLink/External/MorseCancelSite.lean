module

public import TwoLink.External.MorseCancelHighEnd

/-!
# The two feet of an index-one attachment on the intervening regular level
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

variable (A : Stage f 0 3) (D : Stage f 1 2) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  (p : Sphere 0) {z : A.B.Space} {w : E 2} {δ : ℝ}

def home : Set A.B.Space := range A.crossing.upper.sphereMap

def angle (z : A.B.Space) := A.crossing.upper.sphereInv z

def foot (z : A.B.Space) := D.A.incl (e z)

def site (w : E 2) := e.symm (D.crossing.lower.param (p,(compress 1 D.d).symm w))

def disk (z : A.B.Space) : E 2 := (D.chart (A.foot D e z)).2

def side (z : A.B.Space) : E 1 := (D.chart (A.foot D e z)).1

omit [IsManifold (𝓡 3) ∞ X] in
lemma home_iff : z ∈ A.home ↔ A.B.incl z ∉ A.N.exterior A.d :=
  ⟨by rintro ⟨q,rfl⟩; exact A.crossing.upper.sphere_not_mem q,
    fun h => ⟨_,A.crossing.upper.sphere_right h⟩⟩

lemma home_open : IsOpen A.home := by
  rw [show A.home = A.B.incl ⁻¹' (A.N.exterior A.d)ᶜ from Set.ext fun _ => A.home_iff]
  exact A.crossing.upper.closed.isOpen_compl.preimage A.B.incl_smooth.continuous

lemma home_closed [T2Space X] : IsClosed A.home :=
  (isCompact_range A.crossing.upper.sphere_smooth.continuous).isClosed

lemma angle_smooth (h : z ∈ A.home) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ A.angle z :=
  A.crossing.upper.sphereInv_smooth (A.home_iff.mp h)

lemma foot_smooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (A.foot D e) :=
  D.A.incl_smooth.comp e.contMDiff

lemma foot_height (z : A.B.Space) : f (A.foot D e z) = f D.x-D.d :=
  D.A.height _

lemma disk_smooth (h : A.foot D e z ∈ D.chart.source) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (A.disk D e) z :=
  contDiffAt_snd.contMDiffAt.comp z ((D.chart_smooth h).comp z (A.foot_smooth D e z))

lemma site_smooth (hw : ‖w‖ < limit D.d) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (A.site D e p) w :=
  (e.symm.contMDiff _).comp w ((D.crossing.lower.param_smooth _).comp w
    (contMDiffAt_const.prodMk (decompress_smooth D.d hw).contMDiffAt))

lemma site_zero : A.site D e p 0 = e.symm (D.crossing.lower.tube.map (p,0)) := by
  rw [site,compress,OpenPartialHomeomorph.univBall_symm_apply_center]
  rfl

lemma site_source (w : E 2) : A.foot D e (A.site D e p w) ∈ D.chart.source := by
  rw [foot,site,e.apply_symm_apply]
  exact (D.outside.mp (D.crossing.lower.param_in _)).1

lemma disk_site (hw : ‖w‖ < limit D.d) : A.disk D e (A.site D e p w) = w := by
  rw [disk,foot,site,e.apply_symm_apply,← D.lower_read,D.crossing.lower.read_param]
  apply (compress 1 D.d).right_inv
  rw [compress_target 1 D.positive]
  exact mem_ball_zero_iff.mpr hw

lemma foot_width (h : A.foot D e z ∈ D.chart.source) :
    width (D.chart (A.foot D e z)) = (‖A.disk D e z‖^2+D.d)*‖A.disk D e z‖^2 := by
  have hh := D.chart_height h
  rw [height,A.foot_height] at hh
  rw [width,disk]
  congr 1
  linarith

lemma site_disk (h : A.foot D e z ∈ D.chart.source) (hw : ‖A.disk D e z‖ < limit D.d) :
    A.site D e (unit (A.side D e z)) (A.disk D e z) = z := by
  have ho := D.outside.mpr ⟨h,by
    rw [A.foot_width D e h]
    exact (limit_iff D.positive (norm_nonneg _)).mp hw⟩
  have hr := D.crossing.lower.param_inverse (x := e z) ho
  rw [Face.inverse,D.lower_read,readCap] at hr
  rw [site,side,disk,foot,hr,e.symm_apply_apply]

lemma foot_small (hd : 8*δ ≤ D.d) (hw : ‖A.disk D e z‖^2 ≤ 2*δ) :
    ‖A.disk D e z‖ < limit D.d := by
  rw [limit_iff D.positive (norm_nonneg _)]
  have h := D.positive
  have hl : ‖A.disk D e z‖^2 ≤ D.d/4 := by linarith
  nlinarith [mul_le_mul (show ‖A.disk D e z‖^2 + D.d ≤ 2*D.d by linarith)
    hl (sq_nonneg _) (by positivity)]

lemma foot_box (h : A.foot D e z ∈ D.chart.source) (hd : 8*δ ≤ D.d)
    (hw : ‖A.disk D e z‖^2 ≤ 2*δ) : A.foot D e z ∈ D.box := by
  apply D.in_box h
  · rw [A.foot_height,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos D.positive]
    linarith [D.positive]
  rw [A.foot_width D e h]
  exact ((limit_iff D.positive (norm_nonneg _)).mp (A.foot_small D e hd hw)).le

end Stage
end TwoLink.External.Morse
