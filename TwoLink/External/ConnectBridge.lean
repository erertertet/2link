module

public import TwoLink.External.ConnectRegular
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Path connectivity of the replacement level inside the patch

The level consists of two graphs over the closed three-dimensional
annulus from radius R/2 to radius R. They overlap along their common
inner sphere. No choice of a path through the old components is needed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect.Neck

open scoped Topology ContDiff
open Function Set Metric Filter Trace.Ends

def shell (R : ℝ) := {u : E 3 | R/2 ≤ ‖u‖ ∧ ‖u‖ ≤ R}

def arm (R a : ℝ) (u : E 3) : Box := (a * Real.sqrt (1 - rise R u),u,0)

def bridge (R : ℝ) := {z ∈ patch R | cut R z = 0}

lemma arm_continuous (R a : ℝ) : Continuous (arm R a) :=
  (continuous_const.mul (continuous_const.sub (rise_smooth R).continuous).sqrt).prodMk
    (continuous_id.prodMk continuous_const)

variable {R : ℝ} (hR : 0 < R)
include hR

lemma shell_connected : IsPathConnected (shell R) := by
  let d (z : ℝ × E 3) := z.1 • z.2
  have hd : Continuous d := by unfold d;fun_prop
  have he : shell R = d '' (Icc (R/2) R ×ˢ sphere (0:E 3) 1) := by
    ext u
    constructor
    · rintro ⟨hl,hr⟩
      have hp : 0 < ‖u‖ := by linarith
      exact ⟨(‖u‖,FrameTube.normalize u),⟨⟨hl,hr⟩,mem_sphere_zero_iff_norm.mpr
        (FrameTube.normalize_unit (norm_pos_iff.mp hp))⟩,smul_inv_smul₀ hp.ne' _⟩
    rintro ⟨⟨s,v⟩,⟨⟨hl,hr⟩,hv⟩,rfl⟩
    have hp : 0 ≤ s := by linarith
    have hn : ‖d (s,v)‖ = s := by
      rw [show d (s,v) = s • v from rfl,norm_smul,Real.norm_of_nonneg hp,
        mem_sphere_zero_iff_norm.mp hv,mul_one]
    exact ⟨hl.trans hn.ge,hn.le.trans hr⟩
  have hdim : 1 < Module.rank ℝ (E 3) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  rw [he]
  exact (((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (by linarith))).prod
    (isPathConnected_sphere hdim _ (by norm_num))).image hd

lemma arm_subset {a : ℝ} (ha : a^2 = 1) : arm R a '' shell R ⊆ bridge R := by
  rintro _ ⟨u,⟨hl,hr⟩,rfl⟩
  have hs : basic R (arm R a u) = 0 := by
    have hn := sub_nonneg.mpr ((rise_le_one hR).mpr hl)
    change 1 - (a * Real.sqrt (1 - rise R u))^2 - rise R u = 0
    rw [mul_pow,ha,Real.sq_sqrt hn]
    ring
  refine ⟨?_,cut_zero_iff.mpr ⟨hs,rfl⟩⟩
  have ht := le_one_of_zero hs
  refine ⟨⟨by linarith [neg_le_abs (arm R a u).1],by linarith [le_abs_self (arm R a u).1]⟩,?_⟩
  change (u,(0:ℝ)) ∈ closedBall (0:Cross) R
  rw [mem_closedBall_zero_iff,Prod.norm_def,norm_zero]
  exact max_le hr hR.le

lemma bridge_eq : bridge R = arm R 1 '' shell R ∪ arm R (-1) '' shell R := by
  refine Subset.antisymm ?_ (union_subset (arm_subset hR (by norm_num)) (arm_subset hR (by norm_num)))
  rintro ⟨s,u,w⟩ ⟨⟨_,hu⟩,hz⟩
  obtain ⟨h,hw⟩ := cut_zero_iff.mp hz
  obtain rfl : w = 0 := hw
  change 1 - s^2 - rise R u = 0 at h
  have hu' : ‖u‖ ≤ R := by
    have hh : ‖(u,(0:ℝ))‖ ≤ R := mem_closedBall_zero_iff.mp hu
    rw [Prod.norm_def] at hh
    exact (le_max_left _ _).trans hh
  have h₁ : rise R u ≤ 1 := by nlinarith
  have hk : u ∈ shell R := ⟨(rise_le_one hR).mp h₁,hu'⟩
  have he : s^2 = (Real.sqrt (1-rise R u))^2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr h₁)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h' | h'
  · exact Or.inl ⟨u,hk,Prod.ext ((one_mul _).trans h'.symm) rfl⟩
  exact Or.inr ⟨u,hk,Prod.ext ((neg_one_mul _).trans h'.symm) rfl⟩

theorem bridge_connected : IsPathConnected (bridge R) := by
  rw [bridge_eq hR]
  refine ((shell_connected hR).image (arm_continuous _ _)).union
    ((shell_connected hR).image (arm_continuous _ _)) ?_
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x := (0:E 3))).mpr (half_pos hR).le
  have he := mem_sphere_zero_iff_norm.mp hu
  have hh : u ∈ shell R := ⟨he.ge,by linarith⟩
  exact ⟨arm R 1 u,⟨u,hh,rfl⟩,⟨u,hh,by simp [arm,(rise_one hR).mpr he]⟩⟩

end TwoLink.External.Meridian.Connect.Neck
