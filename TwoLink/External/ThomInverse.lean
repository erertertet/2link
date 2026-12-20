module

public import TwoLink.External.ThomLocal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Product coordinates for an immersed three-disk

At a fixed point a single complementary plane is enough. Extend the
local parametrization by translation along this plane and apply the
ordinary inverse function theorem.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Function Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace

theorem supplementary {A : E 3 →L[ℝ] E 5} (hi : Injective A) :
    ∃ B : E 2 →L[ℝ] E 5, Bijective (A.coprod B) := by
  let K := LinearMap.range A.toLinearMap
  have hk : Module.finrank ℝ K = 3 :=
    (LinearMap.finrank_range_of_inj (f := A.toLinearMap) hi).trans finrank_euclideanSpace_fin
  have hn := K.finrank_add_finrank_orthogonal
  rw [hk,finrank_euclideanSpace_fin] at hn
  let j : E 2 ≃L[ℝ] Kᗮ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin]; omega)
  let B := Kᗮ.subtypeL.comp j.toContinuousLinearMap
  have hb : Injective B := Subtype.val_injective.comp j.injective
  have ht : Injective (A.coprod B).toLinearMap := by
    intro u v h
    change A u.1 + B u.2 = A v.1 + B v.2 at h
    have eq : A (u.1 - v.1) = B (v.2 - u.2) := by
      rw [map_sub,map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
    have hz : A (u.1 - v.1) = 0 :=
      Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint _ ⟨_,rfl⟩
        (eq.symm ▸ (j (v.2 - u.2)).property)
    have h₁ := sub_eq_zero.mp (hi (hz.trans (map_zero _).symm))
    rw [h₁] at h
    exact Prod.ext h₁ (hb (add_left_cancel h))
  exact ⟨B,ht,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A.coprod B).toLinearMap) (by
      rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin])).mp ht⟩

theorem offset {f : E 3 → E 5} {x : E 3} (hf : ContDiffAt ℝ 1 f x)
    (hi : Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph (E 3 × E 2) (E 5),
      (x,0) ∈ e.source ∧ ∀ u, e (u,0) = f u := by
  obtain ⟨B,hB⟩ := supplementary hi
  let g (p : E 3 × E 2) := f p.1 + B p.2
  let D := (fderiv ℝ f x).coprod B
  let d := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hB.1)
    (LinearMap.range_eq_top.mpr hB.2)
  have h : ContDiffAt ℝ 1 g (x,0) :=
    (hf.comp (x,0) (f := Prod.fst) contDiffAt_fst).add
      (B.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have h' : HasFDerivAt g d.toContinuousLinearMap (x,0) :=
    (((hf.differentiableAt one_ne_zero).hasFDerivAt).comp
      (x,0) (f := Prod.fst) hasFDerivAt_fst).add (B.hasFDerivAt.comp _ hasFDerivAt_snd)
  refine ⟨h.toOpenPartialHomeomorph _ h' one_ne_zero,
    h.mem_toOpenPartialHomeomorph_source h' one_ne_zero,fun u => ?_⟩
  change f u + B 0 = f u
  rw [map_zero,add_zero]

theorem straighten {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    [IsManifold (𝓡 5) ∞ Y] {f : E 3 → Y} {x : E 3} (hf : ContMDiffAt (𝓡 3) (𝓡 5) ∞ f x)
    (hi : Injective (mfderiv (𝓡 3) (𝓡 5) f x)) :
    ∃ e : OpenPartialHomeomorph (E 3 × E 2) Y,
      (x,0) ∈ e.source ∧ ∀ᶠ u in 𝓝 x, e (u,0) = f u := by
  let c := chartAt (E 5) (f x)
  have hcx : f x ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ c (f x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hcx
  have hd : OpenPartialHomeomorph.MDifferentiable (𝓡 5) (𝓡 5) c :=
    mdifferentiable_chart _
  have hg : ContDiffAt ℝ 1 (c ∘ f) x :=
    (hc.comp x (f := f) hf).contDiffAt.of_le (by simp)
  have hm : Injective (mfderiv (𝓡 3) (𝓡 5) (c ∘ f) x) := by
    rw [mfderiv_comp x (hd.mdifferentiableAt hcx) (hf.mdifferentiableAt (by simp))]
    exact (hd.mfderiv_injective hcx).comp hi
  have hgi : Injective (fderiv ℝ (c ∘ f) x) := by
    rw [mfderiv_eq_fderiv] at hm
    intro u v h
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    apply e.symm.injective
    apply hm
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e,
      ContinuousLinearEquiv.apply_symm_apply,h]
  obtain ⟨e,hs,he⟩ := offset hg hgi
  refine ⟨e.trans c.symm,⟨hs,?_⟩,?_⟩
  · change e (x,0) ∈ c.target
    rw [he]
    exact c.map_source hcx
  · filter_upwards [hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcx)] with u hu
    rw [OpenPartialHomeomorph.trans_apply,he]
    exact c.left_inv hu

end TwoLink.External.Thom
