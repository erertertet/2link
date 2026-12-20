module

public import TwoLink.External.FrameFit
public import TwoLink.External.SurgeryPolar
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lifting the surgery overlap to ordinary vector spaces

The polar exchange keeps the radius of the punctured normal disk.
On the extra line used for stabilization we reverse the radial sign.
This makes the two radial directions rotate into each other and gives
a nonsingular interpolation to the identity.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Transition

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Product SurgerySpace

variable {m : ℕ}

lemma unit_normalize {x : E (m+1)} (hx : x ≠ 0) :
    (unit x).val = normalize x := unit_val hx

lemma normalize_sphere (x : Sphere m) : normalize x.val = x.val := by
  simp [normalize]

lemma radius_self (x : Sphere m) : radius x x.val = 1 := by
  have h : DifferentiableAt ℝ norm x.val := (contDiffAt_norm ℝ (n := 1)
    (sphere_nonzero x)).differentiableAt one_ne_zero
  exact h.fderiv_norm_self.trans (norm_eq_of_mem_sphere x)

lemma radius_unit {x : E (m+1)} (hx : x ≠ 0) :
    radius (unit x) = fderiv ℝ norm x := by
  unfold radius
  rw [unit_val hx]
  exact fderiv_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx))

lemma normalize_deriv {x : E (m+1)} (hx : x ≠ 0) (v : E (m+1)) :
    fderiv ℝ normalize x v = ‖x‖⁻¹ • (v - (fderiv ℝ norm x v) • normalize x) := by
  have he : ((norm : E (m+1) → ℝ) • normalize) =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) _
  have h : DifferentiableAt ℝ norm x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_smul h ((normalize_smooth hx).differentiableAt (by simp)),fderiv_id] at hh
  have h' := DFunLike.congr_fun hh v
  have h₁ : ‖x‖ • (fderiv ℝ normalize x v) + (fderiv ℝ norm x v) • normalize x = v := h'
  rw [← eq_sub_iff_add_eq.mpr h₁,inv_smul_smul₀ (norm_ne_zero_iff.mpr hx)]

abbrev New := P 3 2
abbrev Old := P 1 4

def exchange (u : V 3 2) : V 1 4 :=
  ((2 - ‖u.1‖) • normalize u.2, ‖u.2‖ • normalize u.1)

variable {z : New}

lemma exchange_smooth (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ exchange (includePoint z) := by
  have h₁ : ContDiffAt ℝ ∞ norm z.1.val := contDiffAt_norm ℝ (sphere_nonzero z.1)
  have h₂ : ContDiffAt ℝ ∞ norm z.2 := contDiffAt_norm ℝ hz
  exact ((contDiffAt_const.sub (h₁.comp (includePoint z) contDiffAt_fst)).smul
      ((normalize_smooth hz).comp (includePoint z) contDiffAt_snd)).prodMk
    ((h₂.comp (includePoint z) contDiffAt_snd).smul
      ((normalize_smooth (sphere_nonzero z.1)).comp (includePoint z) contDiffAt_fst))

lemma exchange_point (hz : z.2 ≠ 0) : exchange (includePoint z) = includePoint (flip z) := by
  norm_num [exchange,includePoint,SurgerySpace.flip,unit_normalize hz,normalize_sphere]

lemma exchange_near (hz : z.2 ≠ 0) :
    project ∘ exchange =ᶠ[𝓝 (includePoint z)] flip ∘ project := by
  have h₁ : 0 < 2 - ‖(includePoint z).1‖ := by simp [includePoint]
  have h₂ : (includePoint z).1 ≠ 0 := sphere_nonzero _
  filter_upwards [((continuous_const.sub continuous_fst.norm).continuousAt
    (x := includePoint z)).eventually (lt_mem_nhds h₁),
    continuous_fst.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds h₂),
    continuous_snd.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show (includePoint z).2 ≠ 0 from hz))] with u hu hu₁ hu₂
  change 0 < 2 - ‖u.1‖ at hu
  have he : angle ((2 - ‖u.1‖) • normalize u.2) = unit u.2 := by
    have ha : (2 - ‖u.1‖) • normalize u.2 ≠ 0 := by
      rw [← unit_normalize hu₂]
      exact smul_ne_zero (ne_of_gt hu) (sphere_nonzero _)
    apply Subtype.ext
    rw [angle_val ha,← unit_normalize hu₂]
    simp [normalize,norm_smul,abs_of_pos hu,inv_smul_smul₀ (ne_of_gt hu)]
  exact Prod.ext he (congrArg (‖u.2‖ • ·) (angle_val hu₁).symm)

def alpha (z : New) (a : E 2) (c : E 4) : E 2 :=
  ‖z.2‖⁻¹ • (a - radius (unit z.2) a • (unit z.2).val) -
    radius z.1 c • (unit z.2).val

def beta (z : New) (a : E 2) (c : E 4) : E 4 :=
  ‖z.2‖ • (c - radius z.1 c • z.1.val) + radius (unit z.2) a • z.1.val

lemma alpha_radius (z : New) (a : E 2) (c : E 4) :
    radius (unit z.2) (alpha z a c) = -radius z.1 c := by
  simp [alpha,map_sub,map_smul,radius_self]

lemma beta_radius (z : New) (a : E 2) (c : E 4) :
    radius z.1 (beta z a c) = radius (unit z.2) a := by
  simp [beta,map_sub,map_add,map_smul,radius_self]

lemma exchange_deriv (hz : z.2 ≠ 0) (a : E 2) (c : E 4) :
    fderiv ℝ exchange (includePoint z) (c,a) = (alpha z a c,beta z a c) := by
  have h₁ : DifferentiableAt ℝ norm z.1.val :=
    (contDiffAt_norm ℝ (n := 1) (sphere_nonzero z.1)).differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ norm z.2 :=
    (contDiffAt_norm ℝ (n := 1) hz).differentiableAt one_ne_zero
  have h₃ := (normalize_smooth hz).differentiableAt (by simp)
  have h₄ := (normalize_smooth (sphere_nonzero z.1)).differentiableAt (by simp)
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := includePoint z)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := includePoint z)
  have hu := ((h₁.hasFDerivAt.comp (includePoint z) hf).const_sub 2).smul
    (h₃.hasFDerivAt.comp (includePoint z) hs)
  have hv := (h₂.hasFDerivAt.comp (includePoint z) hs).smul
    (h₄.hasFDerivAt.comp (includePoint z) hf)
  refine (DFunLike.congr_fun (hu.prodMk hv).fderiv (c,a)).trans ?_
  change ((2 - ‖z.1.val‖) • (fderiv ℝ normalize z.2 a) +
      (-fderiv ℝ norm z.1.val c) • normalize z.2,
    ‖z.2‖ • (fderiv ℝ normalize z.1.val c) + (fderiv ℝ norm z.2 a) • normalize z.1.val) = _
  rw [normalize_deriv hz,normalize_deriv (sphere_nonzero z.1),normalize_sphere,
    norm_eq_of_mem_sphere z.1]
  unfold alpha beta
  rw [radius_unit hz,unit_normalize hz]
  norm_num [radius,sub_eq_add_neg]

lemma flip_vector (hz : z.2 ≠ 0) (a : E 2) (c : E 4) :
    mfderiv (I 3 2) (I 1 4) SurgerySpace.flip z (vector z (c,a)) =
      vector (SurgerySpace.flip z) (alpha z a c,beta z a c) := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (includePoint z)).symm (c,a)
  have h₁ := mfderiv_comp_apply_of_eq (includePoint z)
    ((flip_smooth hz).mdifferentiableAt (by simp))
    ((project_smooth z).mdifferentiableAt (by simp)) (project_val z) w
  have h₂ := mfderiv_comp_apply_of_eq (includePoint z)
    ((project_smooth (SurgerySpace.flip z)).mdifferentiableAt (by simp))
    ((exchange_smooth hz).contMDiffAt.mdifferentiableAt (by simp)) (exchange_point hz) w
  unfold w at h₁ h₂
  rw [project_deriv] at h₁
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,exchange_deriv hz] at h₂
  have he := DFunLike.congr_fun ((exchange_near hz).mfderiv_eq
    (I := 𝓘(ℝ,V 3 2)) (I' := I 1 4)) w
  refine h₁.symm.trans (he.symm.trans (h₂.trans ?_))
  exact project_deriv (SurgerySpace.flip z) _

end TwoLink.External.FrameTube.Transition
