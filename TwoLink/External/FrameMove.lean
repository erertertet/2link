module

public import TwoLink.External.FrameTransport
public import TwoLink.External.FrameRadius
public import TwoLink.External.DiskLocal

/-!
# Moving the core of a product tube

A compactly supported diffeomorphism of the normal space extends by
the identity to the ambient manifold. Compactness of the base of the
tube keeps its support away from the frontier of the chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Polar

namespace Displacement

lemma translate {v : E 3} (hv : v ∈ ball 0 1) :
    ∃ A : Motion 3, A.map 0 = v ∧ ∀ x ∉ ball 0 1, A.map x = x := by
  let f (z : E 3) := z + v
  have hf : f 0 = v := zero_add _
  have hd : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    rw [show fderiv ℝ f 0 = _ from ((hasFDerivAt_id 0).add_const v).fderiv]
    exact show 0 < LinearMap.det (LinearMap.id : E 3 →ₗ[ℝ] E 3) by simp
  obtain ⟨A,hA,hfix⟩ := Motion.localize zero_lt_one univ_mem (by unfold f; fun_prop) hd
    (hf ▸ hv)
  exact ⟨A,hA.eq_of_nhds.trans hf,hfix⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] {e : Domain → Y}

local instance : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

lemma inverse_smooth (ho : Topology.IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph model (𝓡 5) ∞ e) {y : Y} (hy : y ∈ range e) :
    ContMDiffAt (𝓡 5) model ∞ (invFun e) y := by
  obtain ⟨z,rfl⟩ := hy
  have h := hd z
  have hn := h.localInverse_open_source.mem_nhds h.localInverse_mem_source
  apply (h.contMDiffOn_localInverse.contMDiffAt hn).congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  exact (congrArg (invFun e) (h.localInverse_right_inv hw).symm).trans
    (leftInverse_invFun ho.injective _)

open Classical in
def shift (e : Domain → Y) (A : Motion 3) (y : Y) : Y :=
  if y ∈ range e then e ((invFun e y).1,A.map (invFun e y).2) else y

omit [ChartedSpace (E 5) Y] in
lemma shift_apply (ho : Topology.IsOpenEmbedding e) (A : Motion 3) (z : Domain) :
    shift e A (e z) = e (z.1,A.map z.2) := by
  simp only [shift,ite_eq_left (mem_range_self z),leftInverse_invFun ho.injective z]

omit [TopologicalSpace Y] [ChartedSpace (E 5) Y] in
lemma shift_out (A : Motion 3) {y : Y} (hy : y ∉ range e) :
    shift e A y = y := by
  simp only [shift,ite_eq_right hy]

omit [ChartedSpace (E 5) Y] in
lemma inverse (ho : Topology.IsOpenEmbedding e) (A : Motion 3) :
    LeftInverse (shift e A.symm) (shift e A) := by
  intro y
  by_cases h : y ∈ range e
  · obtain ⟨z,rfl⟩ := h
    rw [shift_apply ho,shift_apply ho]
    simp [Motion.symm]
  · rw [shift_out _ h,shift_out _ h]

omit [ChartedSpace (E 5) Y] in
lemma shift_mapsTo (ho : Topology.IsOpenEmbedding e) (A : Motion 3) {U : Set Y}
    (hu : ∀ z, e z ∈ U) : MapsTo (shift e A) U U := by
  intro y hy
  by_cases h : y ∈ range e
  · obtain ⟨z,rfl⟩ := h
    rw [shift_apply ho]
    exact hu _
  · rw [shift_out _ h]
    exact hy

variable [T2Space Y]

lemma shift_smooth (ho : Topology.IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph model (𝓡 5) ∞ e)
    (A : Motion 3) (hfix : ∀ x ∉ ball 0 1, A.map x = x) :
    ContMDiff (𝓡 5) (𝓡 5) ∞ (shift e A) := by
  intro y
  by_cases hy : y ∈ range e
  · have hi := inverse_smooth ho hd hy
    have hm := hi.fst.prodMk ((A.smooth.contMDiff _).comp y hi.snd)
    apply ((hd _).contMDiffAt.comp y hm).congr_of_eventuallyEq
    filter_upwards [ho.isOpen_range.mem_nhds hy] with z hz
    simp only [shift,ite_eq_left hz,comp_apply]
  · let K := e '' ((univ : Set S) ×ˢ closedBall 0 1)
    have hk : IsCompact K :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).image ho.continuous
    have hky : y ∉ K := fun h => hy (image_subset_range _ _ h)
    apply (contMDiffAt_id (I := 𝓡 5)).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hky] with z hz
    by_cases he : z ∈ range e
    · obtain ⟨x,rfl⟩ := he
      have hx : x.2 ∉ ball (0 : E 3) 1 := fun h =>
        hz ⟨x,⟨mem_univ _,ball_subset_closedBall h⟩,rfl⟩
      rw [shift_apply ho,hfix _ hx]
      rfl
    · exact shift_out _ he

def diffeo (ho : Topology.IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph model (𝓡 5) ∞ e)
    (A : Motion 3) (hfix : ∀ x ∉ ball 0 1, A.map x = x) :
    Diffeomorph (𝓡 5) (𝓡 5) Y Y ∞ where
  toEquiv := ⟨shift e A,shift e A.symm,inverse ho A,inverse ho A.symm⟩
  contMDiff_toFun := shift_smooth ho hd A hfix
  contMDiff_invFun := shift_smooth ho hd A.symm fun x hx =>
    A.map.symm_apply_eq.mpr (hfix x hx).symm

end Displacement

end TwoLink.External.FrameTube
