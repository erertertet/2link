module

public import TwoLink.External.FibreSurgery
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The equatorial surgery model

Split the four normal coordinates as the two directions in the fibre
and the two meridian directions. The inclusion of the planar slice and
the inclusion of the equator commute with both polar changes of chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.PlanePair

open Set Function Filter Topology Metric Manifold SurgerySpace
open scoped Topology ContDiff Manifold

def iso : WithLp 2 (E 2 × E 2) ≃ₗᵢ[ℝ] E 4 :=
  ((stdOrthonormalBasis ℝ _).reindex (finCongr (by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (E 2) (E 2)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,finrank_euclideanSpace_fin]))).repr

def pack : (E 2 × E 2) ≃L[ℝ] E 4 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E 2) (E 2)).symm.trans iso.toContinuousLinearEquiv

def along : E 4 →L[ℝ] E 2 := (ContinuousLinearMap.fst ℝ _ _).comp pack.symm.toContinuousLinearMap
def normal : E 4 →L[ℝ] E 2 := (ContinuousLinearMap.snd ℝ _ _).comp pack.symm.toContinuousLinearMap

lemma pack_norm (v w : E 2) : ‖pack (v,w)‖^2 = ‖v‖^2 + ‖w‖^2 := by
  change ‖iso (WithLp.toLp 2 (v,w))‖ ^ 2 = _
  rw [iso.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  rfl

@[simp] lemma fst (v w : E 2) : along (pack (v,w)) = v :=
  congrArg Prod.fst (pack.symm_apply_apply (v,w))

@[simp] lemma snd (v w : E 2) : normal (pack (v,w)) = w :=
  congrArg Prod.snd (pack.symm_apply_apply (v,w))

@[simp] lemma parts (v : E 4) : pack (along v,normal v) = v := pack.apply_symm_apply _

def axis : E 2 →L[ℝ] E 4 := pack.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

@[simp] lemma axis_fst (v : E 2) : along (axis v) = v := fst _ _
@[simp] lemma axis_snd (v : E 2) : normal (axis v) = 0 := snd _ _
@[simp] lemma axis_norm (v : E 2) : ‖axis v‖ = ‖v‖ := by
  have h : ‖axis v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖pack (v,0)‖ ^ 2 = _
    simp [pack_norm]
  nlinarith [norm_nonneg (axis v),norm_nonneg v]

lemma axis_ne {v : E 2} : axis v ≠ 0 ↔ v ≠ 0 := by rw [← norm_ne_zero_iff,axis_norm,norm_ne_zero_iff]

def equator (x : Sphere 1) : Sphere 3 :=
  ⟨axis x.val,mem_sphere.mpr (by rw [dist_zero_right,axis_norm,norm_eq_of_mem_sphere])⟩

@[simp] lemma equator_val (x : Sphere 1) : (equator x).val = axis x.val := rfl

lemma equator_range (x : Sphere 3) : normal x.val = 0 ↔ x ∈ range equator := by
  constructor
  · intro h
    have he : axis (along x.val) = x.val := by
      change pack (along x.val,0) = _
      rw [← h,parts]
    refine ⟨⟨along x.val,mem_sphere.mpr ?_⟩,Subtype.ext he⟩
    rw [dist_zero_right,← axis_norm,he,norm_eq_of_mem_sphere]
  rintro ⟨y,rfl⟩
  exact axis_snd y.val

lemma axis_unit {v : E 2} (hv : v ≠ 0) : unit (axis v) = equator (unit v) := by
  apply Subtype.ext
  rw [unit_val (axis_ne.mpr hv),axis_norm,equator_val,unit_val hv,map_smul]

def plane (x : Patch 1 1) : Patch 1 3 := (x.1,axis x.2)
def band (z : Patch 1 1) : Patch 3 1 := (equator z.1,z.2)

lemma polar_plane {z : Patch 1 1} (hz : z.2 ≠ 0) : flip (plane z) = band (flip z) := by
  exact Prod.ext (axis_unit hz) (congrArg (fun r : ℝ => r • z.1.val) (axis_norm z.2))

lemma polar_band (z : Patch 1 1) : flip (band z) = plane (flip z) := by
  simp only [SurgerySpace.flip,plane,band,equator_val,map_smul]

lemma band_range (z : Patch 3 1) : normal z.1.val = 0 ↔ z ∈ range band := by
  rw [equator_range]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(x,z.2),Prod.ext h rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.1,rfl⟩

lemma band_smooth : ContMDiff (Model 1 1) (Model 3 1) ∞ band := by
  have : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (E (3+1)) = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff (𝓡 1) (𝓡 4) ∞ (fun x : Sphere 1 => axis x.val) :=
    axis.contDiff.contMDiff.comp contMDiff_coe_sphere
  have he : ContMDiff (𝓡 1) (𝓡 3) ∞ equator :=
    hs.codRestrict_sphere (n := 3) fun x => (equator x).property
  exact (he.comp contMDiff_fst).prodMk contMDiff_snd

def unpack (z : Patch 3 1) : Patch 1 1 := (unit (along z.1.val),z.2)

lemma unpack_left : LeftInverse unpack band := by
  intro x
  refine Prod.ext ?_ rfl
  change unit (along (axis x.1.val)) = _
  rw [axis_fst]
  simpa using unit_smul x.1 (by norm_num : (0:ℝ) < 1)

lemma unpack_smooth (x : Patch 1 1) :
    ContMDiffAt (Model 3 1) (Model 1 1) ∞ unpack (band x) := by
  have : Fact (Module.finrank ℝ (E (3+1)) = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : along (band x).1.val ≠ 0 := by
    rw [show (band x).1.val = axis x.1.val from rfl,axis_fst,← norm_ne_zero_iff,
      norm_eq_of_mem_sphere]
    exact one_ne_zero
  have hd : ContMDiff (Model 3 1) (𝓡 2) ∞
      (fun z : Patch 3 1 => along z.1.val) :=
    along.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)
  exact ((unit_smooth hn).comp (band x) (f := fun z : Patch 3 1 => along z.1.val)
    (hd _)).prodMk contMDiffAt_snd

lemma band_deriv (x : Patch 1 1) :
    Injective (mfderiv (Model 1 1) (Model 3 1) band x) := by
  have h : IsDiffImmersionAt (Model 1 1) (Model 3 1) band x := by
    apply IsDiffImmersionAt.of_comp ((band_smooth x).mdifferentiableAt (by simp))
      ((unpack_smooth x).mdifferentiableAt (by simp))
    have hi : IsDiffImmersionAt (Model 1 1) (Model 1 1) id x := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact hi.congr (Eventually.of_forall unpack_left)
  exact h.mfderiv_injective

end TwoLink.External.PlanePair
