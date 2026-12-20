module

public import TwoLink.External.EngulfHomSmooth

/-!
# Horizontal tangent vectors in a homotopy

A vector in the kernel of a time slice can be detected using the ordinary
derivative of the coordinate representation on a product domain.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Function Filter Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {p : ℕ} {G H : E p × ℝ → X} {z : E p × ℝ} {w : E p}

def Lost (H : E p × ℝ → X) (z : E p × ℝ) (w : E p) : Prop :=
  mfderiv (𝓡 p) (𝓡 5) (H ∘ fun x => (x,z.2)) z.1
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1).symm w) = 0

lemma lost_congr (h : G =ᶠ[𝓝 z] H) : Lost G z w ↔ Lost H z w := by
  have ht : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  unfold Lost
  rw [(h.comp_tendsto ht).mfderiv_eq,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_eq_zero_iff _ (tangentSpaceCast _ _ _).injective]

lemma lost_iff_injective (H : E p × ℝ → X) (z : E p × ℝ) :
    (∀ w, Lost H z w → w = 0) ↔
      Injective (mfderiv (𝓡 p) (𝓡 5) (fun x => H (x,z.2)) z.1) := by
  let L := mfderiv (𝓡 p) (𝓡 5) (fun x => H (x,z.2)) z.1
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1
  constructor
  · intro h u v he
    apply sub_eq_zero.mp
    apply e.injective
    rw [map_zero]
    apply h
    change L (e.symm (e (u-v))) = 0
    rw [e.symm_apply_apply,map_sub,sub_eq_zero]
    exact he
  · intro h w hw
    have hu : e.symm w = 0 := h (hw.trans (map_zero L).symm)
    exact e.symm.injective (hu.trans (map_zero _).symm)

lemma lost_in_cell (e : Cell X) {g : E p × ℝ → E 5}
    (hg : ContDiffAt ℝ ∞ g z) (he : H =ᶠ[𝓝 z] e.map ∘ g) :
    Lost H z w ↔ fderiv ℝ g z (w,0) = 0 := by
  let u := fun x : E p => (x,z.2)
  have du : HasFDerivAt u ((ContinuousLinearMap.id ℝ (E p)).prod (0 : E p →L[ℝ] ℝ)) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hgu := (hg.differentiableAt (by simp)).hasFDerivAt.comp z.1 du
  have hi := ((e.regular ((g ∘ u) z.1)).isDiffImmersionAt (by simp)).mfderiv_injective
  rw [lost_congr he]
  change mfderiv (𝓡 p) (𝓡 5) (e.map ∘ (g ∘ u)) z.1 _ = 0 ↔ _
  rw [mfderiv_comp z.1 ((e.regular _).contMDiffAt.mdifferentiableAt (by simp))
      hgu.differentiableAt.mdifferentiableAt,
    ContinuousLinearMap.comp_apply,map_eq_zero_iff _ hi,mfderiv_eq_fderiv,hgu.fderiv]
  simp

end TwoLink.External.Engulf.Sweep
