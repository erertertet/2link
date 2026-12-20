module

public import TwoLink.External.FibreSurgery

/-!
# Thickening an interior compact subset of a fibre

The normal translation constructed on the ambient manifold turns a
sheet into a product chart. Reading the meridian coordinate recovers
the vertical parameter. On the horizontal kernel, injectivity follows
from the immersion of the sheet itself.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Filter Set Function Manifold Ambient Topology Metric MeridianAttach
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

abbrev thickModel := (𝓡 3).prod (𝓡 2)

theorem thick_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E 3) X] [ChartedSpace (E 5) Y] {x : X} {f : X × E 2 → Y}
    {e : X → Y} {g : Y → E 2} (he : Injective (mfderiv (𝓡 3) (𝓡 5) e x))
    (hf : ContMDiffAt thickModel (𝓡 5) ∞ f (x,0))
    (hg : ContMDiffAt (𝓡 5) (𝓡 2) ∞ g (f (x,0))) (hc : ∀ x, f (x,0) = e x)
    (hr : g ∘ f =ᶠ[𝓝 (x,(0:E 2))] Prod.snd) :
    Injective (mfderiv thickModel (𝓡 5) f (x,0)) := by
  have h₁ : MDifferentiableAt (𝓡 3) thickModel (fun z => (id z,(0:E 2))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h₂ := hr.mfderiv_eq (I := thickModel) (I' := 𝓡 2)
  rw [mfderiv_comp _ (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)),mfderiv_snd] at h₂
  rw [injective_iff_map_eq_zero]
  rintro ⟨u,v⟩ h
  have hv := DFunLike.congr_fun h₂ (u,v)
  let T := tangentSpaceCast (𝓡 2) (0:E 2) (g (f (x,0)))
  change mfderiv (𝓡 5) (𝓡 2) g (f (x,0)) (mfderiv thickModel (𝓡 5) f (x,0) (u,v)) = T v at hv
  rw [h,map_zero] at hv
  have hv' : v = 0 := T.injective (hv.symm.trans (map_zero T).symm)
  subst v
  have hu := mfderiv_comp_apply x (f := fun z => (id z,(0:E 2)))
    (hf.mdifferentiableAt (by simp)) h₁ u
  rw [show f ∘ (fun z => (id z,(0:E 2))) = e from funext hc,
    mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
    mfderiv_id,mfderiv_const] at hu
  exact Prod.ext (he ((hu.trans h).trans (map_zero _).symm)) rfl

theorem thick_local_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E 3) X] [ChartedSpace (E 5) Y] {x : X × E 2} {f : X × E 2 → Y}
    (h : IsImmersionAt thickModel (𝓡 5) ∞ f x) : ∃ U ∈ 𝓝 x, InjOn f U := by
  refine ⟨h.domChart.source,h.domChart.open_source.mem_nhds h.mem_domChart_source,?_⟩
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (f z) = h.equiv (h.domChart z,0) := by
    have hz' : z ∈ (h.domChart.extend thickModel).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend thickModel).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend thickModel).left_inv hz'] at hh
    exact hh
  intro y hy z hz h'
  have hh := h.equiv.injective ((he y hy).symm.trans ((congrArg h.codChart h').trans (he z hz)))
  exact h.domChart.injOn hy hz (congrArg Prod.fst hh)

namespace Meridian.Trace.State.Sheet

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} (A : S.Sheet i B) (G : NormalShift.Motion S.V.Y)
  (h : S.Regular)
  (ht : ∀ z ∈ S.V.region ∩ S.fibre i, NormalShift.Translates (S.read i) G.go z)

def thicken (q : B.X × E 2) := G.go (A.e q.1,q.2)

lemma thicken_zero (x : B.X) : A.thicken G (x,0) = A.e x := G.center _

lemma thicken_smooth {x : B.X} (hx : x ∈ B.K) :
    ∀ᶠ q in 𝓝 (x,(0:E 2)), ContMDiffAt thickModel (𝓡 5) ∞ (A.thicken G) q := by
  have hv : Tendsto (fun q : B.X × E 2 => (A.e q.1,q.2)) (𝓝 (x,0)) (𝓝 (A.e x,0)) :=
    ((A.smooth _ hx).self_of_nhds.continuousAt.comp (f := Prod.fst) continuousAt_fst).prodMk_nhds
      continuousAt_snd
  filter_upwards [continuousAt_fst.eventually (A.smooth x hx),
    hv.eventually (G.smooth (A.e x))] with q he hg
  exact hg.comp q ((he.comp q contMDiffAt_fst).prodMk contMDiffAt_snd)

include ht in
lemma thicken_read {x : B.X} (hx : x ∈ _root_.interior B.K) :
    S.read i ∘ A.thicken G =ᶠ[𝓝 (x,(0:E 2))] Prod.snd := by
  have hx' := interior_subset hx
  have hv : Tendsto (fun q : B.X × E 2 => (A.e q.1,q.2)) (𝓝 (x,0)) (𝓝 (A.e x,0)) :=
    ((A.smooth _ hx').self_of_nhds.continuousAt.comp (f := Prod.fst) continuousAt_fst).prodMk_nhds
      continuousAt_snd
  filter_upwards [hv.eventually (ht _ (A.into hx')),continuousAt_fst
    (mem_interior_iff_mem_nhds.mp hx)] with q hq hm
  exact hq.trans (by rw [S.read_zero (A.into hm).2,zero_add])

include h ht in
lemma thicken_immersion {x : B.X} (hx : x ∈ _root_.interior B.K) :
    IsImmersionAt thickModel (𝓡 5) ∞ (A.thicken G) (x,0) := by
  have hx' := interior_subset hx
  have hs := A.thicken_smooth G hx'
  have hg : ContMDiffAt (𝓡 5) (𝓡 2) ∞ (S.read i) (A.thicken G (x,0)) := by
    rw [A.thicken_zero]
    exact (h i _ (A.into hx')).smooth.self_of_nhds
  have hi := thick_injective (A.immersion _ hx') hs.self_of_nhds hg
    (A.thicken_zero G) (A.thicken_read G ht hx)
  refine NormalForm.immersion ?_ ?_ hs
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hi) ?_
  · simp [ModelWithCorners.IsInteriorPoint,thickModel]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D hd
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hd]),by simp⟩

end Meridian.Trace.State.Sheet
end TwoLink.External
