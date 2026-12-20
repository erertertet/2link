module

public import TwoLink.External.NormalForm
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The inverse function theorem at interior points of manifolds

An immersion between models of equal finite dimension is a local
diffeomorphism near an interior point with interior image.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.NormalForm

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H G : Type} [TopologicalSpace H] [TopologicalSpace G]
    {L : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ B G}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace G Y] {f : X → Y} {p : X}

lemma Change.local_diffeo {g : Y → X} {q : Y} (h : Change L J f g p q) :
    IsLocalDiffeomorphAt L J ∞ f p := by
  obtain ⟨s,hs,os,xs⟩ := mem_nhds_iff.mp (h.forward.and h.left)
  obtain ⟨t,ht,ot,yt⟩ := mem_nhds_iff.mp (h.backward.and h.right)
  let d : PartialDiffeomorph L J X Y ∞ :=
    { toFun := f
      invFun := g
      source := s ∩ f ⁻¹' t
      target := t ∩ g ⁻¹' s
      map_source' := fun x hx => ⟨hx.2,show g (f x) ∈ s by rw [(hs hx.1).2]; exact hx.1⟩
      map_target' := fun y hy => ⟨hy.2,show f (g y) ∈ t by rw [(ht hy.1).2]; exact hy.1⟩
      left_inv' := fun _ hx => (hs hx.1).2
      right_inv' := fun _ hy => (ht hy.1).2
      open_source := isOpen_iff_mem_nhds.mpr fun _ hx =>
        inter_mem (os.mem_nhds hx.1) ((hs hx.1).1.continuousAt.preimage_mem_nhds (ot.mem_nhds hx.2))
      open_target := isOpen_iff_mem_nhds.mpr fun _ hy =>
        inter_mem (ot.mem_nhds hy.1) ((ht hy.1).1.continuousAt.preimage_mem_nhds (os.mem_nhds hy.2))
      contMDiffOn_toFun := fun _ hx => (hs hx.1).1.contMDiffWithinAt
      contMDiffOn_invFun := fun _ hy => (ht hy.1).1.contMDiffWithinAt }
  exact ⟨d,⟨xs,show f p ∈ t by rwa [h.at_point]⟩,fun _ _ => rfl⟩

lemma eventually_local (h : IsLocalDiffeomorphAt L J ∞ f p) :
    ∀ᶠ x in 𝓝 p, IsLocalDiffeomorphAt L J ∞ f x := by
  obtain ⟨φ,hp,he⟩ := h
  filter_upwards [φ.open_source.mem_nhds hp] with x hx
  exact ⟨φ,hx,he⟩

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [IsManifold L ∞ X] [IsManifold J ∞ Y]

theorem local_inverse (hp : L.IsInteriorPoint p) (hq : J.IsInteriorPoint (f p))
    (hf : ∀ᶠ x in 𝓝 p, ContMDiffAt L J ∞ f x)
    (hi : IsDiffImmersionAt L J f p)
    (dim : Module.finrank ℝ A = Module.finrank ℝ B) :
    IsLocalDiffeomorphAt L J ∞ f p := by
  let g := writtenInExtChartAt L J p f
  let a := extChartAt L p p
  have ha := Change.chart hp
  have hb := Change.chart hq
  have hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z := by
    have ht := hi.continuousAt.tendsto.comp ha.symm.tends
    filter_upwards [ha.backward,ha.symm.tends.eventually hf,ht.eventually hb.forward]
      with z hz hz' hz''
    exact contMDiffAt_iff_contDiffAt.mp (hz''.comp z (hz'.comp z hz))
  have he : g a = extChartAt J (f p) (f p) := by
    change extChartAt J (f p) (f ((extChartAt L p).symm (extChartAt L p p))) = _
    rw [ha.other]
  let d := fderiv ℝ g a
  have hd : Injective d := by
    have hin := hi.mfderiv_injective
    rw [mfderiv,ite_eq_left hi.mdifferentiableAt,
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hp)] at hin
    intro x y h
    apply (tangentSpaceCastModel L p).symm.injective
    apply hin
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (tangentSpaceCastModel J (f p)).symm h
  have hs : Surjective d :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d.toLinearMap) dim).mp hd
  let e := (LinearEquiv.ofBijective d.toLinearMap ⟨hd,hs⟩).toContinuousLinearEquiv
  obtain ⟨u,hu⟩ := invert (e := e) hg
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [he] at hu
  have h := (ha.trans hu).trans hb.symm
  have heq : f =ᶠ[𝓝 p] ((extChartAt J (f p)).symm ∘ (g ∘ extChartAt L p)) := by
    filter_upwards [ha.left,hi.continuousAt.eventually hb.left] with x hx hy
    change f x = (extChartAt J (f p)).symm
      (extChartAt J (f p) (f ((extChartAt L p).symm (extChartAt L p x))))
    rw [hx,hy]
  apply Change.local_diffeo (g := ((extChartAt L p).symm ∘ u) ∘ extChartAt J (f p)) (q := f p)
  refine ⟨rfl,hf,h.backward,?_,?_⟩
  · filter_upwards [h.left,heq] with x hx hx'
    rw [hx']
    exact hx
  filter_upwards [h.right,h.symm.tends.eventually heq] with y hy hy'
  exact hy'.trans hy

end TwoLink.External.NormalForm
