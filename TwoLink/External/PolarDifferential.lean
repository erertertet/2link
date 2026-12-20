module

public import TwoLink.External.Polar
public import TwoLink.External.NormalForm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness and rank in polar coordinates

On the punctured open unit ball both changes of coordinates are smooth.
The local inverse identities transport the split injectivity of the
differential. The local normal form theorem is separated from these
calculations.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open Manifold
open scoped Manifold ContDiff unitInterval Topology

variable (b : Bool) {n : ℕ}

lemma smooth_radius : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (radius b) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨radius_continuous b,?_⟩
  cases b
  · exact contMDiff_subtypeVal_Icc
  · exact contMDiff_const.sub contMDiff_subtypeVal_Icc

lemma smooth_radial : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n+1)) ∞ (radial b (n := n)) := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun x : Sphere n × I => (radius b x.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp ((smooth_radius b).comp contMDiff_snd)
  exact hs.smul ((contMDiff_coe_sphere (E := E (n+1)) (n := n)).comp contMDiff_fst)

lemma smooth_decode {y : E (n+1)} (h : 0 < ‖y‖) (hu : ‖y‖ < 1) :
    ContMDiffAt (𝓡 (n+1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (decode b (n := n)) y := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let V : TopologicalSpace.Opens (E (n+1)) :=
    ⟨{z | 0 < ‖z‖ ∧ ‖z‖ < 1},(isOpen_Ioo.preimage continuous_norm)⟩
  have hs : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ (fun z : V => ‖z.val‖) := by
    intro z
    have ht : ContDiffAt ℝ ∞ norm z.val := contDiffAt_norm ℝ (norm_pos_iff.mp z.property.1)
    exact ht.contMDiffAt.comp z (contMDiff_subtypeVal z)
  have hf : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)) ∞ (fun z : V => ‖z.val‖⁻¹ • z.val) := by
    intro z
    exact ((hs z).inv₀ z.property.1.ne').smul (contMDiff_subtypeVal z)
  have hm (z : V) : ‖z.val‖⁻¹ • z.val ∈ Metric.sphere 0 1 := by
    have nz : ‖z.val‖ ≠ 0 := z.property.1.ne'
    simp [norm_smul,nz]
  let t : V → I := fun z => ⟨‖z.val‖,z.property.1.le,z.property.2.le⟩
  have ht : ContMDiff (𝓡 (n+1)) (𝓡∂ 1) ∞ t :=
    contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨hs.continuous.subtype_mk _,hs⟩
  have hd : ContMDiff (𝓡 (n+1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun z : V => decode b (n := n) z.val) := by
    refine ((hf.codRestrict_sphere (n := n) hm).prodMk ((smooth_radius b).comp ht)).congr ?_
    intro z
    let p : Sphere n × I := (⟨_,hm z⟩,radius b (t z))
    have hp : radial b p = z.val := by
      simp only [p,radial,twice,t,smul_inv_smul₀ z.property.1.ne']
    exact (congrArg (decode b (n := n)) hp.symm).trans
      (left b p (by simp only [p,twice]; exact z.property.1))
  exact (contMDiffAt_subtype_iff (f := decode b (n := n)) (x := (⟨y,h,hu⟩ : V))).mp
    (hd ⟨y,h,hu⟩)

lemma radius_interior (t : I) (h : 0 < radius b t) (hu : radius b t < 1) :
    t ∈ Set.Ioo (0 : I) 1 := by
  cases b
  · exact ⟨h,hu⟩
  · change 0 < σ t at h
    change σ t < 1 at hu
    exact ⟨unitInterval.symm_lt_symm.mp (by simpa using hu),
      unitInterval.symm_lt_symm.mp (by simpa using h)⟩

lemma decode_interior {y : E (n+1)} (h : 0 < ‖y‖) (hu : ‖y‖ < 1) :
    (decode b y).2 ∈ Set.Ioo (0 : I) 1 := by
  have he := norm_radial b (decode b y)
  rw [right b h hu.le] at he
  exact radius_interior b _ (show (0 : ℝ) < (radius b _ : ℝ) by rwa [← he])
    (show (radius b _ : ℝ) < 1 by rwa [← he])

lemma radial_diff_immersion {x : Sphere n × I} (h : 0 < radius b x.2) (hu : radius b x.2 < 1) :
    IsDiffImmersionAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n+1)) (radial b) x := by
  have hd := smooth_decode b (y := radial b x)
    (by rw [norm_radial]; exact h) (by rw [norm_radial]; exact hu)
  apply IsDiffImmersionAt.of_comp ((smooth_radial b x).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) id x := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact Function.injective_id
  apply hi.congr
  have ct : ContinuousAt (fun p : Sphere n × I => radius b p.2) x :=
    ((radius_continuous b).comp continuous_snd).continuousAt
  exact (ct.eventually (lt_mem_nhds h)).mono fun p hp => left b p hp

lemma decode_diff_immersion {y : E (n+1)} (h : 0 < ‖y‖) (hu : ‖y‖ < 1) :
    IsDiffImmersionAt (𝓡 (n+1)) ((𝓡 n).prod (𝓡∂ 1)) (decode b) y := by
  apply IsDiffImmersionAt.of_comp ((smooth_decode b h hu).mdifferentiableAt (by simp))
    ((smooth_radial b _).mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt (𝓡 (n+1)) (𝓡 (n+1)) id y := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact Function.injective_id
  apply hi.congr
  exact (continuous_norm.continuousAt.eventually (Ioo_mem_nhds h hu)).mono fun z hz =>
    right b hz.1 hz.2.le

theorem polarImmersion : PolarImmersion := by
  intro lower d p x h hu h' hu' hd hi
  have he : IsDiffImmersionAt (𝓡 3) (𝓡 5) d x := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_eq_fderiv]
    exact hi
  apply interior_normal_form _ _ (radius_interior lower _ h hu) (decode_interior lower (n := 4) h' hu')
  · have ct := (smooth_radial lower p).continuousAt
    have cd : ContinuousAt (fun q : Sphere 2 × I => ‖d (radial lower q)‖) p :=
      (ContinuousAt.comp (f := radial lower) (x := p) hd.self_of_nhds.continuousAt ct).norm
    filter_upwards [ct.eventually hd, cd.eventually (Ioo_mem_nhds h' hu')] with q hq hy
    exact (smooth_decode lower (n := 4) hy.1 hy.2).comp q
      (hq.contMDiffAt.comp q (smooth_radial lower q))
  · have hcomp : IsDiffImmersionAt ((𝓡 2).prod (𝓡∂ 1)) (𝓡 5)
        (d ∘ radial lower) p :=
      IsDiffImmersionAt.comp (f := radial lower) (x := p) he
        (radial_diff_immersion lower (x := p) h hu)
    exact IsDiffImmersionAt.comp (f := d ∘ radial lower) (x := p)
      (decode_diff_immersion lower (n := 4) h' hu') hcomp

/-- Once a common inner collar is arranged, no separate smooth gluing
or differential-topology assumption is needed. -/
theorem punctureAndGlue_of_round (h : RoundPosition) : PunctureAndGlue :=
  punctureAndGlue h polarImmersion

end TwoLink.External.Polar
