module

public import TwoLink.Reduction
public import Mathlib.Topology.UrysohnsLemma

/-!
# Pushing the punctured normal disk of a local product chart

Interpolating the radius towards half the chart radius stays in the
punctured disk. Retaining the choice of angular direction as a separate
compact parameter also describes limits over points of the deleted
zero section.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open scoped unitInterval Topology
open Function Set Filter Metric Topology

variable {M : Type} {S : Set M} {r : ℝ}

abbrev Body (S : Set M) (r : ℝ) := ↥(S ×ˢ ball (0 : E 2) r)

def dir (v : E 2) : Sphere 1 :=
  if h : v ≠ 0 then
    ⟨‖v‖⁻¹ • v,by
      simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr h]⟩
  else Classical.choice ((NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort)

lemma dir_val {v : E 2} (hv : v ≠ 0) : (dir v).val = ‖v‖⁻¹ • v := by
  simp [dir,hv]

lemma dir_continuous {v : E 2} (hv : v ≠ 0) : ContinuousAt dir v := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have h : ContinuousAt (fun u : E 2 => ‖u‖⁻¹ • u) v :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
  apply h.congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hv] with w hw
  exact (dir_val hw).symm

def scale (r : ℝ) (t : I) (v : E 2) :=
  (1 - t.val) * ‖v‖ + t.val * (r/2)

lemma scale_lt (hr : 0 < r) (t : I) {v : E 2} (hv : v ∈ ball (0 : E 2) r) :
    scale r t v < r := by
  rw [mem_ball,dist_zero_right] at hv
  unfold scale
  rcases t.property.2.eq_or_lt with h | h
  · rw [h]
    linarith
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hv),mul_nonneg t.property.1 hr.le]

lemma scale_nonneg (hr : 0 < r) (t : I) (v : E 2) : 0 ≤ scale r t v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg _))
    (mul_nonneg t.property.1 (half_pos hr).le)

lemma scale_eq_zero (hr : 0 < r) {t : I} {v : E 2} (h : scale r t v = 0) :
    t = 0 ∧ v = 0 := by
  have ht : t.val = 0 := by
    by_contra ht
    have ht' := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg v))
      (mul_pos ht' (half_pos hr))).ne' h
  refine ⟨Subtype.ext ht,?_⟩
  simpa [scale,ht] using h

def move (hr : 0 < r) (t : I) (p : Body S r) (a : Sphere 1) : Body S r :=
  ⟨(p.val.1,scale r t p.val.2 • a.val),p.property.1,by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (scale_nonneg hr _ _),
      norm_eq_of_mem_sphere a,mul_one]
    exact scale_lt hr t p.property.2⟩

lemma move_zero (hr : 0 < r) (p : Body S r) :
    move hr 0 p (dir p.val.2) = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  by_cases h : p.val.2 = 0
  · simp [move,scale,h]
  · simp [move,scale,dir_val h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma move_axis (hr : 0 < r) {t : I} {p : Body S r} {a : Sphere 1}
    (h : (move hr t p a).val.2 = 0) :
    t = 0 ∧ p.val.2 = 0 ∧ move hr t p a = p := by
  have ha : a.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  obtain ⟨ht,hp⟩ := scale_eq_zero hr ((smul_eq_zero.mp
    (show scale r t p.val.2 • a.val = 0 from h)).resolve_right ha)
  exact ⟨ht,hp,Subtype.ext (Prod.ext rfl (h.trans hp.symm))⟩

lemma move_continuous [TopologicalSpace M] (hr : 0 < r) :
    Continuous (fun x : I × Body S r × Sphere 1 => move hr x.1 x.2.1 x.2.2) := by
  apply Continuous.subtype_mk
  unfold scale
  fun_prop

end TwoLink.External.Exterior
