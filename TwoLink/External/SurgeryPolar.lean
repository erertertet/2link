module

public import TwoLink.Reduction
public import TwoLink.External.SmoothJoin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polar coordinates on a surgery overlap

On the complement of the core of Sᵖ × ℝᑫ⁺¹, exchange the two sphere
coordinates and keep the positive radial coordinate. This identifies
the deleted neighborhoods on the two sides of the surgery.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology Classical

abbrev Patch (p q : ℕ) := Sphere p × E (q+1)
abbrev Model (p q : ℕ) := (𝓡 p).prod (𝓡 (q+1))

variable {p q n : ℕ}

def pole (n : ℕ) : Sphere n := Classical.choice
  ((NormedSpace.sphere_nonempty (x := (0 : E (n+1))) (r := 1)).mpr zero_le_one).coe_sort

def unit (v : E (n+1)) : Sphere n :=
  if h : v ≠ 0 then
    ⟨‖v‖⁻¹ • v,by simp [norm_smul,norm_ne_zero_iff.mpr h]⟩
  else pole n

lemma unit_val {v : E (n+1)} (h : v ≠ 0) :
    (unit v : E (n+1)) = ‖v‖⁻¹ • v := by rw [unit,dite_eq_left h]

lemma unit_smul (x : Sphere n) {r : ℝ} (h : 0 < r) :
    unit (r • (x : E (n+1))) = x := by
  have he : ‖r • (x : E (n+1))‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,norm_eq_of_mem_sphere x,mul_one]
  apply Subtype.ext
  rw [unit_val (norm_pos_iff.mp (he.symm ▸ h)),he,inv_smul_smul₀ h.ne']

lemma unit_smooth {v : E (n+1)} (h : v ≠ 0) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ unit v := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let V : Opens (E (n+1)) := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hf : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)) ∞ (fun z : V => ‖z.val‖⁻¹ • z.val) := by
    intro z
    have hn : z.val ≠ 0 := z.property
    have ht : ContDiffAt ℝ ∞ norm z.val := contDiffAt_norm ℝ hn
    exact ((ht.contMDiffAt.comp z (contMDiff_subtypeVal z)).inv₀
      (norm_ne_zero_iff.mpr hn)).smul (contMDiff_subtypeVal z)
  have hm (z : V) : ‖z.val‖⁻¹ • z.val ∈ Metric.sphere 0 1 := by
    rw [← unit_val (show z.val ≠ 0 from z.property)]
    exact (unit z.val).property
  have hg : ContMDiff (𝓡 (n+1)) (𝓡 n) ∞ (fun z : V => unit z.val) :=
    (hf.codRestrict_sphere (n := n) hm).congr fun z => Subtype.ext (unit_val z.property)
  exact (contMDiffAt_subtype_iff (f := unit) (x := (⟨v,h⟩ : V))).mp (hg ⟨v,h⟩)

def flip (x : Patch p q) : Patch q p := (unit x.2,‖x.2‖ • (x.1 : E (p+1)))

@[simp] lemma norm_flip (x : Patch p q) : ‖(flip x).2‖ = ‖x.2‖ := by
  change ‖‖x.2‖ • (x.1 : E (p+1))‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_eq_of_mem_sphere x.1,mul_one]

lemma flip_nonzero {x : Patch p q} (h : x.2 ≠ 0) : (flip x).2 ≠ 0 := by
  rwa [← norm_ne_zero_iff,norm_flip,norm_ne_zero_iff]

lemma flip_flip {x : Patch p q} (h : x.2 ≠ 0) : flip (flip x) = x := by
  apply Prod.ext
  · exact unit_smul _ (norm_pos_iff.mpr h)
  · change ‖(flip x).2‖ • (unit x.2 : E (q+1)) = _
    rw [norm_flip,unit_val h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma flip_sphere (a : Sphere p) (b : Sphere q) :
    flip (a,(b : E (q+1))) = (b,(a : E (p+1))) := by
  have h := unit_smul b (show (0 : ℝ) < 1 by exact one_pos)
  rw [one_smul] at h
  simp only [flip,h,norm_eq_of_mem_sphere b,one_smul]

lemma flip_smooth {x : Patch p q} (h : x.2 ≠ 0) :
    ContMDiffAt (Model p q) (Model q p) ∞ flip x := by
  have : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : ContDiffAt ℝ ∞ norm x.2 := contDiffAt_norm ℝ h
  have hs : ContMDiffAt (Model p q) (𝓡 (q+1)) ∞ Prod.snd x := contMDiff_snd x
  have ha : ContMDiffAt (Model p q) (𝓡 (p+1)) ∞ (fun z => z.1.val) x :=
    ((contMDiff_coe_sphere (E := E (p+1)) (n := p)).comp contMDiff_fst) x
  exact ((unit_smooth h).comp x hs).prodMk ((ht.contMDiffAt.comp x hs).smul ha)

def polar (p q : ℕ) : OpenPartialHomeomorph (Patch p q) (Patch q p) where
  toFun := flip
  invFun := flip
  source := {x | x.2 ≠ 0}
  target := {y | y.2 ≠ 0}
  map_source' _ := flip_nonzero
  map_target' _ := flip_nonzero
  left_inv' _ := flip_flip
  right_inv' _ := flip_flip
  open_source := isClosed_singleton.isOpen_compl.preimage continuous_snd
  open_target := isClosed_singleton.isOpen_compl.preimage continuous_snd
  continuousOn_toFun _ h := (flip_smooth h).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (flip_smooth h).continuousAt.continuousWithinAt

end TwoLink.External.SurgerySpace
