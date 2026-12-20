module

public import TwoLink.External.ParamLevel
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening a germ by interpolation

After matching the first derivative, every interpolant is regular at
the fixed point. A common neighborhood works for the whole interval,
so that localization with a bump function cannot create a second
preimage of the pole.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube
open scoped ContDiff Topology Manifold

local instance : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩

lemma bump {q : Sphere 2} {U : Set (Sphere 2)} (hu : U ∈ 𝓝 q) :
    ∃ b : Sphere 2 → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b ∧ (∀ᶠ x in 𝓝 q, b x = 1) ∧
      (∀ x ∉ U, b x = 0) ∧ ∀ x, b x ∈ times := by
  obtain ⟨b,hb,hz,h⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2)
    (n := ⊤) isClosed_singleton (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu))
  exact ⟨b,b.contMDiff,hb.filter_mono (nhds_le_nhdsSet (mem_singleton q)),hz,h⟩

lemma norm_deriv {f : E 3 → E 3} {q : Sphere 2} (he : f q.val = q.val)
    (hd : HasFDerivAt f (.id ℝ (E 3)) q.val) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (fun x : Sphere 2 => angle (f x.val)) q) := by
  let c := (Subtype.val : Sphere 2 → E 3)
  have hc : MDifferentiableAt (𝓡 2) (𝓡 3) c q :=
    (contMDiff_coe_sphere (E := E (2+1)) (n := 2) (m := ∞) q).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f q.val :=
    mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
  have ha : MDifferentiableAt (𝓡 3) (𝓡 2) angle (f q.val) :=
    (angle_smooth (he.symm ▸ sphere_nonzero q)).mdifferentiableAt (by simp)
  have hi : Injective (mfderiv (𝓡 2) (𝓡 2) (angle ∘ c) q) := by
    rw [show angle ∘ c = (id : Sphere 2 → Sphere 2) from funext angle_sphere,mfderiv_id]
    exact injective_id
  have h' := (angle_smooth (sphere_nonzero q)).mdifferentiableAt (by simp)
  rw [mfderiv_comp q h' hc] at hi
  change Injective (mfderiv (𝓡 2) (𝓡 2) (angle ∘ f ∘ c) q)
  rw [mfderiv_comp q ha (hf.comp q hc),mfderiv_comp q hf hc,mfderiv_eq_fderiv,hd.fderiv]
  change Injective ((mfderiv (𝓡 3) (𝓡 2) angle (f q.val)).comp (mfderiv (𝓡 2) (𝓡 3) c q))
  rw [he]
  exact hi

namespace Anchored

variable {q : Sphere 2} {k : Param} (A : Anchored q k)

def blend (t : ℝ) (z : E 3) : E 3 := z + (1-t) • (A.g z - z)
def turn (p : Sphere 2 × ℝ) := angle (A.blend p.2 p.1.val)

lemma blend_fix (t : ℝ) : A.blend t q.val = q.val := by simp [blend,A.fix]

lemma blend_deriv (t : ℝ) : HasFDerivAt (A.blend t) (.id ℝ (E 3)) q.val := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) q.val
  have h := hi.add ((A.tangent.sub hi).const_smul (1-t))
  rw [sub_self,smul_zero,add_zero] at h
  exact h

lemma blend_smooth (p : Sphere 2 × ℝ) :
    ContMDiffAt (M 2) (𝓡 3) ∞ (fun z : Sphere 2 × ℝ => A.blend z.2 z.1.val) p := by
  have hc : ContMDiffAt (M 2) (𝓡 3) ∞ (fun y : Sphere 2 × ℝ => y.1.val) p :=
    (contMDiff_coe_sphere (E := E (2+1)) (n := 2) _).comp p contMDiffAt_fst
  exact hc.add ((contMDiffAt_const.sub contMDiffAt_snd).smul
    ((((A.smooth _ (sphere_nonzero p.1)).contMDiffAt).comp p hc).sub hc))

lemma turn_smooth {p : Sphere 2 × ℝ} (hp : A.blend p.2 p.1.val ≠ 0) :
    ContMDiffAt (M 2) (𝓡 2) ∞ A.turn p :=
  (angle_smooth hp).comp p (A.blend_smooth p)

lemma turn_fix (t : ℝ) : A.turn (q,t) = q := by simp [turn,A.blend_fix]

lemma turn_regular (t : ℝ) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => A.turn (y,t)) q) :=
  norm_deriv (A.blend_fix t) (A.blend_deriv t)

lemma turn_control :
    ∃ U ∈ 𝓝 q, ∀ (x : Sphere 2), x ∈ U → ∀ t ∈ times,
      A.blend t x.val ≠ 0 ∧ (A.turn (x,t) = q → x = q) := by
  let W := {p : Sphere 2 × ℝ | A.blend p.2 p.1.val ≠ 0}
  have hw : IsOpen W := isClosed_singleton.isOpen_compl.preimage
    (continuous_iff_continuousAt.mpr (fun p => (A.blend_smooth p).continuousAt))
  have hs : {q} ×ˢ times ⊆ W := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    obtain rfl : x = q := hx
    change A.blend t x.val ≠ 0
    rw [A.blend_fix]
    exact sphere_nonzero _
  obtain ⟨V,T,hv,_,hq,ht,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hw hs
  obtain ⟨U,hu,hi⟩ := uniform (q := q) (f := A.turn)
    (fun t ht' => (hw.eventually_mem (hs ⟨mem_singleton q,ht'⟩)).mono fun _ hp =>
      A.turn_smooth hp) (fun t _ => A.turn_regular t)
  refine ⟨U ∩ V,inter_mem hu (hv.mem_nhds (hq (mem_singleton q))),fun x hx t ht' =>
    ⟨h (show (x,t) ∈ V ×ˢ T from ⟨hx.2,ht ht'⟩),fun he => ?_⟩⟩
  exact (hi t ht').1 hx.1 (mem_of_mem_nhds hu) (he.trans (A.turn_fix t).symm)

end Anchored
end TwoLink.External.Param
