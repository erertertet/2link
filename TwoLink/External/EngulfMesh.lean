module

public import TwoLink.External.EngulfCutoff
public import TwoLink.External.EngulfMotion

/-!
# A localized family of compressions on a Euclidean chart

Each member has compact support. At nonzero times it is a diffeomorphism.
At time zero all points off the dual grid in the inner ball land on the
two-dimensional grid. The maps are jointly smooth at time zero off the dual grid.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Metric Function Polar Grid
open scoped ContDiff

def reg (t : ℝ) := t ^ 2 / (1 + t ^ 2)

lemma reg_smooth : ContDiff ℝ ∞ reg :=
  (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2))
    (fun x => (show 1 + x ^ 2 ≠ 0 by positivity))

lemma reg_nonneg (t : ℝ) : 0 ≤ reg t := by unfold reg; positivity

lemma reg_pos {t : ℝ} (h : t ≠ 0) : 0 < reg t := by unfold reg; positivity

lemma reg_lt (t : ℝ) : reg t < 1 := by
  unfold reg
  rw [div_lt_one (by positivity)]
  linarith

@[simp] lemma reg_zero : reg 0 = 0 := by simp [reg]

structure Mesh (R : ℝ) where
  b : Cutoff R
  δ : ℝ
  pos : 0 < δ
  small : 3 * δ < 1
  contract : b.C * (3 * δ) < 1

lemma exists_mesh {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ m : Mesh R, 3 * m.δ < η := by
  obtain ⟨b⟩ := exists_cutoff R hR
  have h := b.pos
  obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < min 1 (min η b.C⁻¹) by positivity)
  obtain ⟨h₁,h₂,h₃⟩ := (show a < 1 ∧ a < η ∧ a < b.C⁻¹ by simpa [lt_min_iff] using ha')
  have hb : 3 * (a/3) = a := by ring
  exact ⟨⟨b,a/3,by positivity,by rwa [hb],
    by rw [hb,mul_comm]; rw [← one_div] at h₃; exact (lt_div_iff₀ h).mp h₃⟩,hb.trans_lt h₂⟩

namespace Mesh

variable {R : ℝ} (m : Mesh R)

def domain (m : Mesh R) := closedBall (0:E 5) ((R+2)/m.δ)

def bad := (fun z => m.δ • z) '' (lattice 0 ∩ m.domain)

def good := (fun z => m.δ • z) '' (lattice (1/2) ∩ m.domain)

def disp (t : ℝ) (x : E 5) := (m.δ * (1 - reg t)) • shift (reg t) (m.δ⁻¹ • x)

def f (t : ℝ) : E 5 → E 5 := m.b.applyField (m.disp t)

lemma disp_bound (t : ℝ) (x : E 5) : ‖m.disp t x‖ ≤ 3 * m.δ := by
  have hδ := m.pos
  rw [disp,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hδ (sub_pos.mpr (reg_lt t))),mul_comm]
  exact mul_le_mul (shift_bound _ _) (mul_le_of_le_one_right hδ.le
    (sub_le_self _ (reg_nonneg t))) (mul_pos hδ (sub_pos.mpr (reg_lt t))).le (by norm_num)

lemma small_disp (t : ℝ) (x : E 5) : m.b.C * ‖m.disp t x‖ < 1 :=
  (mul_le_mul_of_nonneg_left (m.disp_bound t x) m.b.pos.le).trans_lt m.contract

lemma equation (t : ℝ) (x : E 5) :
    x + m.b.b (m.f t x) • m.disp t x = m.f t x :=
  m.b.equation _ (m.small_disp t x)

lemma close (t : ℝ) (x : E 5) : dist (m.f t x) x ≤ 3 * m.δ := by
  have h := m.equation t x
  rw [dist_eq_norm,← h,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (m.b.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (m.b.bound _)).trans (m.disp_bound _ _)

lemma fixed (t : ℝ) {x : E 5} (hx : R+2 ≤ ‖x‖) : m.f t x = x :=
  (m.b.unique (m.small_disp t x) (show x + m.b.b x • m.disp t x = x by
    rw [m.b.outer x hx,zero_smul,add_zero])).symm

lemma domain_iff (x : E 5) : m.δ⁻¹ • x ∈ m.domain ↔ ‖x‖ ≤ R+2 := by
  rw [domain,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos m.pos,inv_mul_eq_div,div_le_div_iff_of_pos_right m.pos]

lemma off_grid {x : E 5} (hx : ‖x‖ ≤ R+2) (hn : x ∉ m.bad) :
    m.δ⁻¹ • x ∉ lattice 0 := fun h =>
  hn ⟨_,⟨h,(m.domain_iff _).mpr hx⟩,smul_inv_smul₀ m.pos.ne' _⟩

lemma collapse {x : E 5} (hx : ‖x‖ ≤ R) (hn : x ∉ m.bad) : m.f 0 x ∈ m.good := by
  have hu : ‖m.f 0 x‖ ≤ R+1 := by
    have he := dist_triangle (m.f 0 x) x 0
    rw [dist_zero_right,dist_zero_right] at he
    linarith [m.close 0 x,m.small]
  have hf := m.equation 0 x
  rw [m.b.inner _ hu,one_smul,disp,reg_zero,sub_zero,mul_one] at hf
  have hg : m.δ⁻¹ • m.f 0 x ∈ lattice (1/2) := by
    rw [← hf,smul_add,inv_smul_smul₀ m.pos.ne']
    exact shift_limit (m.off_grid (by linarith) hn)
  exact ⟨_,⟨hg,(m.domain_iff _).mpr (by linarith)⟩,smul_inv_smul₀ m.pos.ne' _⟩

lemma disp_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    {T : X → ℝ} {z : X → E 5}
    (hT : ContDiffAt ℝ ∞ T p) (hz : ContDiffAt ℝ ∞ z p)
    (h : Valid (reg (T p)) (radii (m.δ⁻¹ • z p))) :
    ContDiffAt ℝ ∞ (fun q => m.disp (T q) (z q)) p := by
  have he := reg_smooth.contDiffAt.comp p hT
  exact (contDiffAt_const.mul (contDiffAt_const.sub he)).smul
    (shift_smooth he ((contDiffAt_const (c := m.δ⁻¹)).smul hz) h)

lemma joint {t : ℝ} {x : E 5} (h : t ≠ 0 ∨ x ∉ m.bad) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E 5 => m.f p.1 p.2) (t,x) := by
  by_cases hx : ‖x‖ ≤ R+2
  · have hv : Valid (reg t) (radii (m.δ⁻¹ • x)) := by
      by_cases ht : t = 0
      · rw [ht,reg_zero,regular_iff]
        exact m.off_grid hx (h.resolve_left (not_ne_iff.mpr ht))
      exact valid_pos (reg_pos ht) (radii_nonneg _)
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × E 5 => m.disp p.1 p.2) (t,x) :=
      m.disp_smooth contDiffAt_fst contDiffAt_snd hv
    exact (m.b.solve_smooth x (m.small_disp t x)).comp (t,x) (contDiffAt_snd.prodMk hd)
  · apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
      (show R+2 < ‖(t,x).2‖ from not_le.mp hx)] with y hy
    exact m.fixed _ (le_of_lt hy)

lemma smooth {t : ℝ} (ht : t ≠ 0) : ContDiff ℝ ∞ (m.f t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (m.joint (x := x) (Or.inl ht)).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma disp_deriv {t : ℝ} (ht : t ≠ 0) (x v : E 5) :
    fderiv ℝ (m.disp t) x v =
      (1 - reg t) • (fderiv ℝ (shift (reg t)) (m.δ⁻¹ • x) v) := by
  have hd := (shift_at (valid_pos (reg_pos ht)
    (radii_nonneg (m.δ⁻¹ • x)))).differentiableAt (by simp)
  have hm := ((hd.hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul m.δ⁻¹)).const_smul (m.δ * (1 - reg t)))
  have he := hm.fderiv
  change fderiv ℝ (m.disp t) x = _ at he
  rw [he]
  change (m.δ * (1 - reg t)) • (fderiv ℝ (shift (reg t)) (m.δ⁻¹ • x) (m.δ⁻¹ • v)) = _
  rw [map_smul,smul_smul,mul_right_comm,mul_inv_cancel₀ m.pos.ne',one_mul]

lemma regular {t : ℝ} (ht : t ≠ 0) (x : E 5) : Injective (fderiv ℝ (m.f t) x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have he := valid_pos (reg_pos ht) (radii_nonneg (m.δ⁻¹ • x))
  have hd : ContDiffAt ℝ ∞ (m.disp t) x := m.disp_smooth contDiffAt_const contDiffAt_id he
  have hk := m.b.kernel (m.small_disp t) hd hv
  rw [m.disp_deriv ht,smul_smul] at hk
  have hp := sub_pos.mpr (reg_lt t)
  exact shift_kernel (reg_nonneg t) he
    (mul_nonneg (m.b.nonneg _) hp.le)
    ((mul_le_of_le_one_left hp.le (m.b.bound _)).trans_lt
      (sub_lt_self _ (reg_pos ht))) v hk

lemma motion {t : ℝ} (ht : t ≠ 0) : ∃ D : Motion 5, (D.map : E 5 → E 5) = m.f t :=
  Motion.of_compact_support (m.smooth ht) (m.regular ht)
    ⟨R+2,fun _ h => m.fixed _ h.le⟩

end Mesh

end TwoLink.External.Engulf
