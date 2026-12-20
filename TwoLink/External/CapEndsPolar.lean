module

public import TwoLink.External.CapEnds
public import TwoLink.External.SurgeryPolar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polar cap coordinates

The collar coordinate t corresponds to radius 1/(1-t). Thus the sphere
at t = 0 is the unit sphere and negative parameters fill its punctured
interior. The inverse is smooth at every nonzero vector.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds

open Set Topology Manifold SurgerySpace
open scoped ContDiff Manifold

abbrev cylinder := Sphere 4 × ℝ
abbrev model := (𝓡 4).prod (𝓘(ℝ,ℝ))

def radial (p : cylinder) : E 5 := (1-p.2)⁻¹ • p.1.val
def cylindrical (v : E 5) : cylinder := (unit v,1 - ‖v‖⁻¹)

lemma norm_radial {p : cylinder} (h : p.2 < 1) : ‖radial p‖ = (1 - p.2)⁻¹ := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr h)),
    norm_eq_of_mem_sphere p.1,mul_one]

lemma radial_ne {p : cylinder} (h : p.2 < 1) : radial p ≠ 0 :=
  norm_pos_iff.mp ((norm_radial h).symm ▸ inv_pos.mpr (sub_pos.mpr h))

lemma cylindrical_lt {v : E 5} (h : v ≠ 0) : (cylindrical v).2 < 1 :=
  sub_lt_self 1 (inv_pos.mpr (norm_pos_iff.mpr h))

lemma cylindrical_radial {p : cylinder} (h : p.2 < 1) : cylindrical (radial p) = p := by
  apply Prod.ext
  · exact unit_smul _ (inv_pos.mpr (sub_pos.mpr h))
  change 1 - ‖radial p‖⁻¹ = p.2
  rw [norm_radial h,inv_inv,sub_sub_cancel]

lemma radial_cylindrical {v : E 5} (h : v ≠ 0) : radial (cylindrical v) = v := by
  change (1 - (1 - ‖v‖⁻¹))⁻¹ • (unit v).val = v
  rw [sub_sub_cancel,inv_inv,unit_val h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma radial_smooth {p : cylinder} (h : p.2 < 1) :
    ContMDiffAt model (𝓡 5) ∞ radial p := by
  have : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiffAt model (𝓘(ℝ,ℝ)) ∞ Prod.snd p := contMDiff_snd p
  have ha : ContMDiffAt model (𝓡 5) ∞ (fun q => q.1.val) p :=
    ((contMDiff_coe_sphere (E := E 5) (n := 4)).comp contMDiff_fst) p
  exact ((contMDiffAt_const.sub hs).inv₀ (sub_pos.mpr h).ne').smul ha

lemma cylindrical_smooth {v : E 5} (h : v ≠ 0) :
    ContMDiffAt (𝓡 5) model ∞ cylindrical v := by
  have ht : ContDiffAt ℝ ∞ norm v := contDiffAt_norm ℝ h
  exact (unit_smooth h).prodMk (contMDiffAt_const.sub
    (ht.contMDiffAt.inv₀ (norm_ne_zero_iff.mpr h)))

def coordinates : OpenPartialHomeomorph cylinder (E 5) where
  toFun := radial
  invFun := cylindrical
  source := {p | p.2 < 1}
  target := {0}ᶜ
  map_source' _ := radial_ne
  map_target' _ := cylindrical_lt
  left_inv' _ := cylindrical_radial
  right_inv' _ := radial_cylindrical
  open_source := isOpen_lt continuous_snd continuous_const
  open_target := isOpen_compl_singleton
  continuousOn_toFun _ h := (radial_smooth h).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (cylindrical_smooth h).continuousAt.continuousWithinAt

end TwoLink.External.CapEnds
