module

public import TwoLink.External.MorseCancelStripe
public import TwoLink.External.NormalForm

/-!
# Joint physical coordinates at a transverse intersection
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold
open Hyperbola

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
open NormalForm

namespace Stripe

variable (T U : Stripe X) {x v : E 1} {q : Sphere 1} {z : X} {δ : ℝ}

def axes (z : X) := (T.read z,U.read z)

lemma convert_axes : Change 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E 1 × E 1)
    (fun p => (T.shrink p.1,U.shrink p.2)) (fun p => (T.expand p.1,U.expand p.2)) 0 0 := by
  have hm : ∀ᶠ p : E 1 × E 1 in 𝓝 0, ‖p.1‖ < limit T.d ∧ ‖p.2‖ < limit U.d :=
    (continuousAt_fst.norm.eventually (gt_mem_nhds (by simpa using limit_pos T.pos))).and
      (continuousAt_snd.norm.eventually (gt_mem_nhds (by simpa using limit_pos U.pos)))
  exact ⟨Prod.ext T.shrink_zero U.shrink_zero,
    Eventually.of_forall (fun p => ((T.shrink_smooth.contDiffAt.comp p contDiffAt_fst).prodMk
      (U.shrink_smooth.contDiffAt.comp p contDiffAt_snd)).contMDiffAt),
    hm.mono (fun p h => (((T.expand_smooth h.1).comp p contDiffAt_fst).prodMk
      ((U.expand_smooth h.2).comp p contDiffAt_snd)).contMDiffAt),
    Eventually.of_forall (fun p => Prod.ext (T.expand_shrink _) (U.expand_shrink _)),
    hm.mono (fun _ h => Prod.ext (T.shrink_expand h.1) (U.shrink_expand h.2))⟩

lemma scalar_axes [IsManifold (𝓡 2) ∞ X] (hz : z ∈ T.tube.trace ∩ U.tube.trace)
    (ht : T.tube.TransverseAt U.tube z) :
    ∃ g, Change (𝓡 2) 𝓘(ℝ,ℝ × ℝ) (fun y => (T.tube.scalar y,U.tube.scalar y)) g z 0 := by
  let F := fun y => (T.tube.scalar y,U.tube.scalar y)
  have hs : ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ × ℝ) ∞ F y := by
    filter_upwards [T.patch_open.eventually_mem (T.tube.trace_subset hz.1),
      U.patch_open.eventually_mem (U.tube.trace_subset hz.2)] with y hy hv
    exact (T.smooth.scalar hy).prodMk_space (U.smooth.scalar hv)
  let φ := extChartAt (𝓡 2) z
  have he := Change.chart (L := 𝓡 2) (x := z) (by simp [ModelWithCorners.IsInteriorPoint])
  have hg : ∀ᶠ y in 𝓝 (φ z), ContDiffAt ℝ ∞ (F ∘ φ.symm) y := by
    filter_upwards [he.backward,he.symm.tends.eventually hs] with y hy h
    exact (h.comp y hy).contDiffAt
  have hi : Bijective (fderiv ℝ (F ∘ φ.symm) (φ z)) := by
    unfold Curve.Tube.TransverseAt at ht
    rw [mfderiv,ite_eq_left (hs.self_of_nhds.mdifferentiableAt (by simp)),
      fderivWithin_of_mem_nhds (by simp)] at ht
    exact ht
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ (F ∘ φ.symm) (φ z))
    (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2)
  have hd : HasFDerivAt (F ∘ φ.symm) (A : E 2 →L[ℝ] ℝ × ℝ) (φ z) :=
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨g,hg'⟩ := invert hg hd
  have h₀ : (F ∘ φ.symm) (φ z) = 0 := by
    rw [comp_apply,show φ.symm (φ z) = z from he.other]
    exact Prod.ext (T.tube.scalar_core hz.1) (U.tube.scalar_core hz.2)
  rw [h₀] at hg'
  refine ⟨φ.symm ∘ g,Prod.ext (T.tube.scalar_core hz.1) (U.tube.scalar_core hz.2),
    hs,(he.trans hg').backward,?_,hg'.right⟩
  filter_upwards [he.left,he.tends.eventually hg'.left] with y hy h
  change g (F (φ.symm (φ y))) = φ y at h
  rw [show φ.symm (φ y) = y from hy] at h
  exact (congrArg φ.symm h).trans hy

lemma inverse_axes [IsManifold (𝓡 2) ∞ X] (hz : z ∈ T.tube.trace ∩ U.tube.trace)
    (ht : T.tube.TransverseAt U.tube z) :
    ∃ g, Change (𝓡 2) 𝓘(ℝ,E 1 × E 1) (T.axes U) g z 0 := by
  obtain ⟨g,hg⟩ := T.scalar_axes U hz ht
  exact ⟨_,hg.trans (T.convert_axes U)⟩

lemma inverse_swap {g : E 1 × E 1 → X}
    (h : Change (𝓡 2) 𝓘(ℝ,E 1 × E 1) (T.axes U) g z 0) :
    Change (𝓡 2) 𝓘(ℝ,E 1 × E 1) (U.axes T) (g ∘ Prod.swap) z 0 :=
  h.trans (Change.linear (ContinuousLinearEquiv.prodComm ℝ (E 1) (E 1)) 0)

end Stripe
end TwoLink.External.Morse.Cancellation
