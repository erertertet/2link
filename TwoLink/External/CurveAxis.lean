module

public import TwoLink.External.CurveJacobian

/-!
# Oriented rectangular coordinates along a regular curve
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold NormalForm
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {γ : ℝ → X} {p : Prop} {O : Orientation X} {t : ℝ}
  {f g : ℝ × ℝ → X}

lemma Orientation.global_sign (O : Orientation X)
    (h : IsLocalDiffeomorph plane (𝓡 2) ∞ f) (x y : ℝ × ℝ) :
    O.pos f x ↔ O.pos f y :=
  isConnected_univ.isPreconnected.induction₂ (fun z w => O.pos f z ↔ O.pos f w)
    (fun z _ => ((O.local_pos _ _ (h z)).mono (fun _ e => e.symm)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (mem_univ x) (mem_univ y)

lemma Orientation.standard (O : Orientation X) {U : Tube X} (h : U.Smooth)
    (a b : Sphere 1) (L : ℝ) :
    O.pos (U.standard b L) (L,0) ↔ O.pos (U.standard a 0) (0,0) := by
  obtain ⟨d,rfl⟩ := rotate_surjective a b
  let k := fun z : ℝ × ℝ => z + (-L,d)
  have he : U.standard (rotate d a) L =ᶠ[𝓝 (L,(0:ℝ))] U.standard a 0 ∘ k := by
    filter_upwards with z
    simp [Tube.standard,k,sub_eq_add_neg,rotate_add]
  have hh : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hx := O.change _ _ _ _ (Tube.standard_local h a 0 _) (Tube.standard_local h _ _ _)
    hh.contDiffAt he
  rw [hx,O.global_sign (Tube.standard_local h a 0) _ (0,0)]
  have hd : fderiv ℝ k (L,0) = ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id (L,(0:ℝ))).add_const (-L,d)).fderiv
  simp [hd]

structure Axis (O : Orientation X) (p : Prop) (γ : ℝ → X)
    (f : ℝ × ℝ → X) (t : ℝ) : Prop where
  chart : IsLocalDiffeomorphAt plane (𝓡 2) ∞ f (t,0)
  along : ∀ᶠ u in 𝓝 t, f (u,0) = γ u
  sign : O.pos f (t,0) ↔ p

namespace Axis

lemma near (h : Axis O p γ f t) : ∀ᶠ u in 𝓝 t, Axis O p γ f u := by
  have ht : Tendsto (fun u => (u,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [ht.eventually (local_near h.chart),h.along.eventually_nhds,
    ht.eventually (O.local_pos _ _ h.chart)] with u hu ha hs
  exact ⟨hu,ha,hs.trans h.sign⟩

lemma congr (h : Axis O p γ f t) (he : g =ᶠ[𝓝 (t,0)] f) : Axis O p γ g t := by
  have hg := local_congr h.chart he
  refine ⟨hg,?_,?_⟩
  · have ht : Tendsto (fun u => (u,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually he,h.along] with u hu ha
    exact hu.trans ha
  · rw [O.change f g id _ h.chart hg contDiffAt_id he]
    simp [h.sign]

theorem exists_axis [IsManifold (𝓡 2) ∞ X] (O : Orientation X) (p : Prop)
    (hγ : ∀ t, RegularAt γ t) (t : ℝ) : ∃ f, Axis O p γ f t := by
  obtain ⟨u,f,hu,he⟩ := Slit.straight hγ t
  have hf := local_of_change hu.symm
  have ha : ∀ᶠ s in 𝓝 t, f (s,0) = γ s := by
    filter_upwards [he,(hγ t).1.continuousAt.eventually hu.left] with s h k
    rwa [← h]
  by_cases hp : O.pos f (t,0) ↔ p
  · exact ⟨f,hf,ha,hp⟩
  let k : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hk (s : ℝ) : k (s,0) = (s,0) := Prod.ext rfl neg_zero
  have hh : IsLocalDiffeomorphAt plane (𝓡 2) ∞ f (k (t,0)) := by rw [hk];exact hf
  have hg := (local_of_change (Change.linear k (t,0))).comp _ _ hh
  refine ⟨_,hg,?_,?_⟩
  · filter_upwards [ha] with s hs
    rw [comp_apply,hk,hs]
  · rw [O.change f _ k _ hh hg k.contDiff.contDiffAt EventuallyEq.rfl,hk]
    have hd : LinearMap.det (fderiv ℝ k (t,0)).toLinearMap = -1 := by
      rw [k.hasFDerivAt.fderiv,det_plane]
      change (1:ℝ)*(-1)-0*(-0) = -1
      norm_num
    rw [hd,iff_false_intro (by norm_num : ¬(0:ℝ) < -1),iff_false]
    tauto


lemma transition (hf : Axis O p γ f t) (hg : Axis O p γ g t) :
    ∃ u : ℝ × ℝ → ℝ × ℝ,
      (∀ᶠ z in 𝓝 (t,0), ContDiffAt ℝ ∞ u z) ∧
      (∀ᶠ s in 𝓝 t, u (s,0) = (s,0)) ∧
      (g =ᶠ[𝓝 (t,0)] f ∘ u) ∧
      0 < LinearMap.det (fderiv ℝ u (t,0)).toLinearMap := by
  have he : f (t,0) = g (t,0) := hf.along.self_of_nhds.trans hg.along.self_of_nhds.symm
  have ha := change_of_local hf.chart
  rw [he] at ha
  have hb := (change_of_local hg.chart).trans ha.symm
  have hu : g =ᶠ[𝓝 (t,0)] f ∘ (hf.chart.localInverse ∘ g) :=
    (hg.chart.contMDiffAt.continuousAt.eventually ha.right).mono (fun _ h => h.symm)
  have hs := hb.forward.mono fun _ h => contMDiffAt_iff_contDiffAt.mp h
  refine ⟨_,hs,?_,hu,?_⟩
  · have ht : Tendsto (fun u => (u,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually ha.left,hf.along,hg.along] with s h₁ h₂ h₃
    rw [comp_apply,h₃,← h₂,h₁]
  · have hh : IsLocalDiffeomorphAt plane (𝓡 2) ∞ f ((hf.chart.localInverse ∘ g) (t,0)) := by
      rw [hb.at_point];exact hf.chart
    have hx := O.change f g _ _ hh hg.chart hs.self_of_nhds hu
    rw [hb.at_point,hf.sign,hg.sign] at hx
    tauto

lemma interpolate (hf : Axis O p γ f t) {u : ℝ × ℝ → ℝ × ℝ}
    (hs : ∀ᶠ z in 𝓝 (t,0), ContDiffAt ℝ ∞ u z)
    (ha : ∀ᶠ s in 𝓝 t, u (s,0) = (s,0))
    (hd : 0 < LinearMap.det (fderiv ℝ u (t,0)).toLinearMap)
    {β : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ β) (hm : β (t,0) ∈ Icc (0:ℝ) 1) :
    Axis O p γ (f ∘ axisBlend β u) t := by
  have he : axisBlend β u (t,0) = (t,0) := axisBlend_fix ha.self_of_nhds
  have hh : IsLocalDiffeomorphAt plane (𝓡 2) ∞ f (axisBlend β u (t,0)) := by
    rw [he];exact hf.chart
  have hk := axisBlend_local hb hm hs hd ha
  have hg := hk.comp _ _ hh
  refine ⟨hg,?_,?_⟩
  · filter_upwards [ha,hf.along] with s h₁ h₂
    rw [comp_apply,axisBlend_fix h₁,h₂]
  · rw [O.change f _ _ _ hh hg (contMDiffAt_iff_contDiffAt.mp hk.contMDiffAt) EventuallyEq.rfl,
      he,iff_true_intro (axisBlend_positive hb hm hs hd ha),iff_true]
    exact hf.sign

end Axis
end TwoLink.External.Curve
