module

public import TwoLink.External.LevelJacobian

/-!
# The surface orientation induced by a stable frame

A change of surface coordinates affects the stabilized Jacobian by
the determinant in the two tangent directions. The two normal blocks
and all auxiliary trivial factors contribute identity maps.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LevelFrame

open Function Filter Set Topology Manifold FrameTube
open scoped ContDiff Topology Manifold

def extend (h : Plane → Plane) : Domain → Domain :=
  Prod.map (Prod.map h id) id

def jacobian (h : Plane → Plane) (z : Plane) : Domain →L[ℝ] Domain :=
  ((fderiv ℝ h z).prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ (E 2))

lemma extended_deriv {h : Plane → Plane} {z : Plane} (hh : ContDiffAt ℝ ∞ h z) :
    HasFDerivAt (extend h) (jacobian h z) (point z) :=
  HasFDerivAt.prodMap (p := point z)
    (HasFDerivAt.prodMap (p := (z,(0:ℝ))) (hh.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_id _)) (hasFDerivAt_id _)

def lift (k : ℕ) (h : Plane → Plane) (z : Plane) : Wide k →L[ℝ] Wide k :=
  (jacobian h z).prodMap (ContinuousLinearMap.id ℝ (E k))

lemma lift_det (k : ℕ) (h : Plane → Plane) (z : Plane) :
    LinearMap.det (lift k h z).toLinearMap = LinearMap.det (fderiv ℝ h z).toLinearMap := by
  change LinearMap.det ((((fderiv ℝ h z).toLinearMap.prodMap (LinearMap.id (M := ℝ))).prodMap
    (LinearMap.id (M := E 2))).prodMap (LinearMap.id (M := E k))) = _
  simp [LinearMap.det_prodMap]

namespace Block

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  [TopologicalSpace Y] [ChartedSpace (E 5) Y] {k : ℕ}
  [IsManifold (𝓡 5) ∞ Y] (B : Block X Y k)
  {f g : Plane → X} {z : Plane} {h : Plane → Plane}

lemma change_matrix (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f (h z))
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ g z)
    (hh : ContDiffAt ℝ ∞ h z) (he : g =ᶠ[𝓝 z] f ∘ h) :
    B.matrix g z = (B.matrix f (h z)).comp (lift k h z) := by
  let p := B.map f (point (h z))
  have hp : B.map f (point (h z)) ∈ (chart p).source := mem_chart_source _ _
  have hz : g z = f (h z) := he.self_of_nhds
  have hp' : B.map g (point z) ∈ (chart p).source := by
    change B.e ((g z,0),0) ∈ _
    rw [hz]
    exact hp
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (B.map f (point (h z))) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp)
  have hi : DifferentiableAt ℝ (chart p ∘ B.map f) (extend h (point z)) :=
    (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (B.regular_map hf).contMDiffAt)).differentiableAt
      (by simp)
  have he' : chart p ∘ B.map g =ᶠ[𝓝 (point z)] (chart p ∘ B.map f) ∘ extend h := by
    have ht : Tendsto (fun v : Domain => v.1.1) (𝓝 (point z)) (𝓝 z) :=
      continuous_fst.fst.continuousAt
    filter_upwards [ht.eventually he] with v hv
    exact congrArg (fun x => chart p (B.e ((x,v.1.2),v.2))) hv
  rw [B.representation hg hp',B.representation hf hp,hz,he'.fderiv_eq,
    fderiv_comp _ hi (extended_deriv hh).differentiableAt,(extended_deriv hh).fderiv]
  rfl

lemma change_jac (hf : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ f (h z))
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) (𝓡 2) ∞ g z)
    (hh : ContDiffAt ℝ ∞ h z) (he : g =ᶠ[𝓝 z] f ∘ h) :
    B.jac g z = B.jac f (h z) * LinearMap.det (fderiv ℝ h z).toLinearMap := by
  rw [jac,jac,B.change_matrix hf hg hh he,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp,lift_det]

def orientation : Curve.Orientation X where
  pos f z := 0 < B.jac f z
  local_pos _ _ := B.sign
  change f g h z hf hg hh he := by
    have h₀ := B.jac_ne hf
    have h₁ := B.jac_ne hg
    rw [B.change_jac hf hg hh he] at h₁ ⊢
    rcases lt_or_gt_of_ne h₀ with hn|hp
    · have hd := (mul_ne_zero_iff.mp h₁).2
      rw [iff_false_left hn.not_gt,not_lt]
      rcases lt_or_gt_of_ne hd with ht|ht
      · exact iff_of_true (mul_pos_of_neg_of_neg hn ht) ht.le
      exact iff_of_false (mul_neg_of_neg_of_pos hn ht).not_gt ht.not_ge
    rw [mul_pos_iff_of_pos_left hp,iff_true_left hp]

end Block
end TwoLink.External.LevelFrame
