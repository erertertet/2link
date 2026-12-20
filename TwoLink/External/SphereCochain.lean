module

public import TwoLink.External.LocalOne
public import TwoLink.External.LocalPrism
public import TwoLink.External.ComplementNormal

/-!
# Degree-two local cochains on the four-sphere

Use two open sets with compact closures in stereographic charts.
Each restriction has a primitive by contraction. The overlap is an
annulus parametrized by the 3-sphere times an interval, so the difference
of the primitives integrates to a potential there.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Filter Topology Metric
open scoped unitInterval

variable {B : Type} [AddCommGroup B]

private theorem chart_exact {U K : Set (Sphere 4)} (p : Sphere 4) (hK : IsCompact K)
    (hU : U ⊆ K) (hp : p ∉ K) (ho : IsOpen U) {c : Sphere 4 → Sphere 4 → Sphere 4 → B}
    (hc : Closed univ c) : Exact U c := by
  have : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 p
  let F : I × Sphere 4 → Sphere 4 := fun z => e.symm ((z.1 : ℝ) • e z.2)
  have h (x : Sphere 4) (hx : x ∈ K) : x ∈ e.source := by
    rw [show e.source = {p}ᶜ from stereographic'_source _]
    exact fun he => hp ((eq_of_mem_singleton he) ▸ hx)
  refine exact_of_contraction (F := F) (v := e.symm 0) hK hU ho hc ?_ ?_ ?_
  · intro t x hx
    have hs : ContinuousAt (fun z : I × Sphere 4 => (z.1 : ℝ) • e z.2) (t,x) :=
      continuous_fst.subtypeVal.continuousAt.smul ((e.continuousAt (h _ hx)).comp
        (continuous_snd.continuousAt (x := (t,x))))
    exact (e.continuousAt_symm (by simp [e])).comp hs
  · intro x _
    simp [F]
  · intro x hx
    simp only [F,show ((1 : I) : ℝ) = 1 from rfl,one_smul,e.left_inv (h _ (hU hx))]

private abbrev R := ↥(Ioo (1 : ℝ) 2)

private def ray : Sphere 3 × R → E 4 := fun p => (p.2.val) • p.1.val

private theorem open_ray : IsOpenEmbedding ray := by
  let i : R → ↥(Ioi (0 : ℝ)) := fun r => ⟨r.val,zero_lt_one.trans r.property.1⟩
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i isOpen_Ioi.isOpenEmbedding_subtypeVal
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (E 4)).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap hi))

private theorem ray_range : range ray = ball (0 : E 4) 2 \ closedBall 0 1 := by
  ext x
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall,dist_zero_right,not_le]
  constructor
  · rintro ⟨⟨u,r⟩,rfl⟩
    have h : 0 < r.val := zero_lt_one.trans r.property.1
    simpa [ray,norm_smul,Real.norm_eq_abs,abs_of_pos h] using
      And.intro r.property.2 r.property.1
  · rintro ⟨h,k⟩
    have nz := (zero_lt_one.trans k).ne'
    refine ⟨(⟨‖x‖⁻¹ • x,by simp [norm_smul,nz]⟩,⟨‖x‖,k,h⟩),?_⟩
    exact smul_inv_smul₀ nz _

theorem sphere_four : Vanishes (Sphere 4) B := by
  intro c hc
  obtain ⟨p⟩ := ((NormedSpace.sphere_nonempty (x := (0 : E 5)) (r := 1)).mpr zero_le_one).coe_sort
  have : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 p
  have target : e.target = univ := stereographic'_target _
  have he : IsOpenEmbedding (e.symm : E 4 → Sphere 4) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_iff_continuousAt.mpr fun x => e.continuousAt_symm (by rw [target]; trivial)
    · have hi := e.symm.injOn
      rwa [show e.symm.source = univ from target,injOn_univ] at hi
    · exact fun s hs => e.symm.isOpen_image_of_subset_source hs
        (by rw [show e.symm.source = univ from target]; exact subset_univ _)
  let U := e.symm '' ball 0 2
  let V := (e.symm '' closedBall 0 1)ᶜ
  have hu : IsOpen U := he.isOpenMap _ isOpen_ball
  have hv : IsOpen V := ((isCompact_closedBall _ _).image he.continuous).isClosed.isOpen_compl
  have cover (x) : x ∈ U ∨ x ∈ V := by
    apply or_iff_not_imp_left.mpr
    exact fun h k => h (image_mono (closedBall_subset_ball (by norm_num : (1:ℝ) < 2)) k)
  refine glue hu hv cover ?_ ?_ ?_
  · apply chart_exact p ((isCompact_closedBall 0 2).image he.continuous)
      (image_mono ball_subset_closedBall) _ hu hc
    rintro ⟨y,_,hy⟩
    have h := e.map_target (x := y) (by rw [target]; trivial)
    rw [show e.source = {p}ᶜ from stereographic'_source _] at h
    exact h hy
  · apply chart_exact (e.symm 0) (he.isOpenMap (ball 0 1) isOpen_ball).isClosed_compl.isCompact
      (compl_subset_compl.mpr (image_mono ball_subset_closedBall)) _ hv hc
    exact fun h => h ⟨0,mem_ball_self zero_lt_one,rfl⟩
  · have : LocallyPathConnectedSpace (Sphere 3 × R) := open_ray.locallyPathConnectedSpace
    have : SimplyConnectedSpace (Sphere 3) := simplyConnected_sphere (by decide)
    have : ContractibleSpace R :=
      (convex_Ioo (𝕜 := ℝ) (1:ℝ) 2).contractibleSpace ⟨3/2,by constructor <;> norm_num⟩
    have : SimplyConnectedSpace (Sphere 3 × R) := ProductTube.simplyConnected_prod
    have h := one_of_openEmbedding (B := B) (he.comp open_ray)
    rw [range_comp,ray_range,Set.image_sdiff he.injective] at h
    exact h

end TwoLink.External.LocalCochain
