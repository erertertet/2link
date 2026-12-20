module

public import TwoLink.External.FrameBlend
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Interpolating a coframe across the replacement tube

Near the new core use the disk extension supplied by the choice of
normal framing. On a middle annulus this is exactly the original
matrix on the old core. Further out restore the old radial variable
and the differential of the surgery exchange at the same time.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Transition

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Product SurgerySpace

variable {k : ℕ} {z : New}

def innerBump : ContDiffBump (0 : E 2) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def outerBump : ContDiffBump (0 : E 2) := ⟨3/4,1,by norm_num,by norm_num⟩

def center (v : E 2) := (1 - innerBump v) • (unit v).val

lemma center_smooth : ContDiff ℝ ∞ center := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds 0 innerBump.rIn_pos] with v hv
    simp [center,innerBump.one_of_mem_closedBall hv]
  apply (((contDiffAt_const (c := (1 : ℝ))).sub innerBump.contDiffAt).smul
    (normalize_smooth hv)).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hv] with w hw
  simp [center,unit_normalize hw]

lemma center_eq {v : E 2} (hv : 1/4 < ‖v‖) : center v = (unit v).val := by
  have hh : innerBump v = 0 := innerBump.zero_of_le_dist (by rw [dist_zero_right]; exact hv.le)
  simp [center,hh]

def weight (z : New) := 1 - outerBump z.2

lemma weight_range (z : New) : weight z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr outerBump.le_one,sub_le_self _ outerBump.nonneg⟩

lemma weight_smooth : ContMDiff (I 3 2) 𝓘(ℝ,ℝ) ∞ weight :=
  contMDiff_const.sub (outerBump.contDiff.contMDiff.comp contMDiff_snd)

lemma weight_zero (hz : ‖z.2‖ ≤ 3/4) : weight z = 0 := by
  have h : outerBump z.2 = 1 :=
    outerBump.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hz)
  simp [weight,h]

lemma weight_one (hz : 1 ≤ ‖z.2‖) : weight z = 1 := by
  have h : outerBump z.2 = 0 :=
    outerBump.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  simp [weight,h]

def point (z : New) : Old :=
  ((SurgerySpace.flip z).1,weight z • (SurgerySpace.flip z).2)

lemma point_smooth (hz : z.2 ≠ 0) : ContMDiffAt (I 3 2) (I 1 4) ∞ point z :=
  (flip_smooth hz).fst.prodMk ((weight_smooth z).smul (flip_smooth hz).snd)

lemma blend_smooth (hz : z.2 ≠ 0) (k : ℕ) :
    ContMDiffAt (I 3 2) 𝓘(ℝ,Row k →L[ℝ] Row k) ∞ (fun u => blend k u (weight u)) z :=
  ((contMDiffAt_const.sub (weight_smooth z)).smul contMDiffAt_const).add
    ((weight_smooth z).smul (turn_smooth hz k))

abbrev MatrixSpace (k : ℕ) := Row k →L[ℝ] FrameSpace k

def bridge (A : Old → MatrixSpace k) (B : E 2 → MatrixSpace k) (z : New) :=
  if ‖z.2‖ < 3/4 then B (center z.2) else (A (point z)).comp (blend k z (weight z))

section

variable {A : Old → MatrixSpace k} {B : E 2 → MatrixSpace k}

lemma bridge_outer (h : ∀ x : Sphere 1, B x.val = A (x,0)) (hz : 1/4 < ‖z.2‖) :
    bridge A B z = (A (point z)).comp (blend k z (weight z)) := by
  unfold bridge
  split
  · next hh =>
    rw [center_eq hz,h,point,weight_zero hh.le,zero_smul,blend_zero]
    rfl
  · rfl

lemma bridge_eq (h : ∀ x : Sphere 1, B x.val = A (x,0)) (hz : 1 ≤ ‖z.2‖) :
    bridge A B z = (A (SurgerySpace.flip z)).comp (turn k z) := by
  rw [bridge_outer h (by linarith),point,weight_one hz,one_smul,blend_one]

lemma bridge_invertible (hA : ∀ p, (A p).IsInvertible) (hB : ∀ v, (B v).IsInvertible)
    (z : New) : (bridge A B z).IsInvertible := by
  unfold bridge
  split
  · exact hB _
  · next h =>
    have hz : z.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (hA _).comp (blend_invertible hz (weight_range z) k)

lemma bridge_smooth (hA : ContMDiff (I 1 4) 𝓘(ℝ,MatrixSpace k) ∞ A)
    (hB : ContDiff ℝ ∞ B) (h : ∀ x : Sphere 1, B x.val = A (x,0)) :
    ContMDiff (I 3 2) 𝓘(ℝ,MatrixSpace k) ∞ (bridge A B) := by
  intro z
  have hc : ContinuousAt (fun u : New => ‖u.2‖) z := continuous_snd.norm.continuousAt
  by_cases hz : ‖z.2‖ < 3/4
  · have hm : ContMDiff (I 3 2) 𝓘(ℝ,MatrixSpace k) ∞ (B ∘ center ∘ (Prod.snd : New → E 2)) :=
      hB.contMDiff.comp (center_smooth.contMDiff.comp contMDiff_snd)
    apply (hm z).congr_of_eventuallyEq
    filter_upwards [hc.eventually (gt_mem_nhds hz)] with u hu
    exact ite_eq_left hu
  · have hv : 1/4 < ‖z.2‖ := by linarith
    have hn : z.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hm := ((hA _).comp z (point_smooth hn)).clm_comp (blend_smooth hn k)
    apply hm.congr_of_eventuallyEq
    filter_upwards [hc.eventually (lt_mem_nhds hv)] with u hu
    exact bridge_outer h hu

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y]
  {e : Old → Y} {T : Stable (I 1 4) e k}

/-- A smooth nonsingular matrix over the new tube agreeing exactly
with the transported coframe outside the closed unit disk. -/
theorem extend_matrix (he : IsSmoothEmbedding (I 1 4) (𝓡 5) ∞ e)
    (h : Matched T) :
    ∃ M : New → MatrixSpace k,
      ContMDiff (I 3 2) 𝓘(ℝ,MatrixSpace k) ∞ M ∧ (∀ z, (M z).IsInvertible) ∧
      ∀ z, 1 ≤ ‖z.2‖ → M z = (matrix T (SurgerySpace.flip z)).comp (turn k z) := by
  obtain ⟨B,hB,hBi,hp⟩ := h
  have hi (p) : (matrix T p).IsInvertible := by
    apply Match.invertible _ (matrix_injective T he p)
    simp only [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  exact ⟨bridge (matrix T) B,bridge_smooth (matrix_smooth T he.contMDiff) hB hp,
    bridge_invertible hi hBi,fun _ => bridge_eq hp⟩

end TwoLink.External.FrameTube.Transition
