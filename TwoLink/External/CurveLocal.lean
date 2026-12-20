module

public import TwoLink.External.CurveSlitChart
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms in surface calculations

We pass between local diffeomorphisms and two-sided inverse germs.
The inverse function criterion requires smoothness on a neighborhood,
with the derivative tested at the center.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Filter Topology Set Function Manifold NormalForm
open scoped Manifold ContDiff

variable {A B H G X Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace G Y] {I : ModelWithCorners ℝ A H}
  {J : ModelWithCorners ℝ B G} {f g : X → Y} {v : Y → X} {x : X} {y : Y}

lemma local_of_change (h : Change I J f v x y) : IsLocalDiffeomorphAt I J ∞ f x := by
  obtain ⟨s,hs,os,xs⟩ := mem_nhds_iff.mp (h.forward.and h.left)
  obtain ⟨t,ht,ot,yt⟩ := mem_nhds_iff.mp (h.backward.and h.right)
  let e : PartialDiffeomorph I J X Y ∞ :=
    { toFun := f
      invFun := v
      source := s ∩ f ⁻¹' t
      target := t ∩ v ⁻¹' s
      map_source' := fun p hp => ⟨hp.2,show v (f p) ∈ s by rw [(hs hp.1).2]; exact hp.1⟩
      map_target' := fun p hp => ⟨hp.2,show f (v p) ∈ t by rw [(ht hp.1).2]; exact hp.1⟩
      left_inv' := fun _ hp => (hs hp.1).2
      right_inv' := fun _ hp => (ht hp.1).2
      open_source := isOpen_iff_mem_nhds.mpr fun p hp => inter_mem (os.mem_nhds hp.1)
        ((hs hp.1).1.continuousAt.preimage_mem_nhds (ot.mem_nhds hp.2))
      open_target := isOpen_iff_mem_nhds.mpr fun p hp => inter_mem (ot.mem_nhds hp.1)
        ((ht hp.1).1.continuousAt.preimage_mem_nhds (os.mem_nhds hp.2))
      contMDiffOn_toFun := fun _ hp => (hs hp.1).1.contMDiffWithinAt
      contMDiffOn_invFun := fun _ hp => (ht hp.1).1.contMDiffWithinAt }
  unfold IsLocalDiffeomorphAt
  exact ⟨e,⟨xs,show f x ∈ t from h.at_point.symm ▸ yt⟩,fun _ _ => rfl⟩

lemma local_near (h : IsLocalDiffeomorphAt I J ∞ f x) :
    ∀ᶠ z in 𝓝 x, IsLocalDiffeomorphAt I J ∞ f z := by
  unfold IsLocalDiffeomorphAt at h ⊢
  obtain ⟨e,he,hh⟩ := h
  filter_upwards [e.open_source.mem_nhds he] with z hz
  exact ⟨e,hz,hh⟩

lemma change_of_local (h : IsLocalDiffeomorphAt I J ∞ f x) :
    Change I J f h.localInverse x (f x) :=
  ⟨rfl,(local_near h).mono (fun _ hd => hd.contMDiffAt),
    (local_near h.localInverse_isLocalDiffeomorphAt).mono (fun _ hd => hd.contMDiffAt),
    h.localInverse_eventuallyEq_left,h.localInverse_eventuallyEq_right⟩

lemma local_congr (h : IsLocalDiffeomorphAt I J ∞ f x) (he : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J ∞ g x := by
  have d := change_of_local h
  refine local_of_change (v := h.localInverse) (y := f x)
    ⟨he.eq_of_nhds,?_,d.backward,?_,?_⟩
  · filter_upwards [d.forward,he.eventually_nhds] with z hz hz'
    exact hz.congr_of_eventuallyEq hz'
  · filter_upwards [d.left,he] with z hz hz'
    rw [hz',hz]
  · filter_upwards [d.right,d.symm.tends.eventually he] with z hz hz'
    exact hz'.trans hz

lemma local_inj (h : IsLocalDiffeomorphAt I J ∞ f x) : ∃ V ∈ 𝓝 x, InjOn f V :=
  ⟨_,(change_of_local h).left,fun _ hu _ hv he =>
    hu.symm.trans ((congrArg h.localInverse he).trans hv)⟩

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  [IsManifold I ∞ X] [IsManifold J ∞ Y]

theorem local_of_mfderiv (hdim : Module.finrank ℝ A = Module.finrank ℝ B)
    (hx : I.IsInteriorPoint x) (hy : J.IsInteriorPoint (f x))
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I J ∞ f z) (hi : Injective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let u := writtenInExtChartAt I J x f
  let a := extChartAt I x x
  have ha := Change.chart hx
  have hb := Change.chart hy
  have hs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ u z := by
    have ht := hf.self_of_nhds.continuousAt.tendsto.comp ha.symm.tends
    filter_upwards [ha.backward,ha.symm.tends.eventually hf,ht.eventually hb.forward]
      with z hz hz' hz''
    exact contMDiffAt_iff_contDiffAt.mp (hz''.comp z (hz'.comp z hz))
  have hu : u a = extChartAt J (f x) (f x) := by
    change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x))) = _
    rw [ha.other]
  let d := fderiv ℝ u a
  have hd : Injective d := by
    rw [mfderiv,ite_eq_left (hf.self_of_nhds.mdifferentiableAt (by simp)),
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)] at hi
    intro s t h
    apply (tangentSpaceCastModel I x).symm.injective
    apply hi
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (tangentSpaceCastModel J (f x)).symm h
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := d.toLinearMap) hdim).mp hd
  let E := ContinuousLinearEquiv.ofBijective d
    (LinearMap.ker_eq_bot.mpr hd) (LinearMap.range_eq_top.mpr hsurj)
  have hD : HasFDerivAt u (E : A →L[ℝ] B) a :=
    (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨v,hv⟩ := NormalForm.invert hs hD
  rw [hu] at hv
  refine local_congr (local_of_change ((ha.trans hv).trans hb.symm)) ?_
  filter_upwards [ha.left,hf.self_of_nhds.continuousAt.eventually hb.left] with p hp hp'
  change f p = (extChartAt J (f x)).symm
    (extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x p))))
  rw [hp,hp']

end TwoLink.External.Curve
