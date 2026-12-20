module

public import TwoLink.External.MorseCancelBridge

/-!
# Smoothness of interpolation under a smooth family of initial data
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

namespace Window

variable {α d β e h c r t : ℝ} (W : Window (α-d) (α+d) (β-e) (β+e))

variable {Y E H : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H Y] {I : ModelWithCorners ℝ E H}
    {u s w x : Y → ℝ} {y : Y}

private lemma sqrt_smooth (hu : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ u y) (hy : 0 < u y) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => Real.sqrt (u z)) y :=
  (contDiffAt_id.sqrt hy.ne').contMDiffAt.comp _ hu

lemma bridge_smooth (hu : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ u y)
    (hs : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ s y) (hw : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ w y)
    (hx : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ x y) (ht : x y ∈ Icc (α+d) (β-e)) (hr : 0 ≤ w y) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => W.bridge (u z) (s z) (w z) (x z)) y := by
  have ha := sqrt_smooth (hx.sub (contMDiffAt_const (c := α))) (W.in_pos ht)
  have hb := sqrt_smooth (((contMDiffAt_const (c := β)).sub hx).add hw) (W.out_pos ht hr)
  exact mix_smooth hu (W.profile_smooth.contDiffAt.contMDiffAt.comp _ hx)
    (mix_smooth (W.middle.smooth.contDiffAt.contMDiffAt.comp _ hx)
      (W.low_smooth.contDiffAt.contMDiffAt.comp _ (ha.smul hs))
      (W.high_smooth.contDiffAt.contMDiffAt.comp _ hb))

lemma outer_smooth (hu : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ u y)
    (hw : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ w y)
    (hx : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ x y) (ht : x y ∈ Icc (α+d) (β-e)) (hr : 0 ≤ w y) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => W.outer (u z) (w z) (x z)) y := by
  have hb := sqrt_smooth (((contMDiffAt_const (c := β)).sub hx).add hw) (W.out_pos ht hr)
  exact mix_smooth (hu.smul (W.first.smooth.contDiffAt.contMDiffAt.comp _ hx))
    hx (W.high_smooth.contDiffAt.contMDiffAt.comp _ hb.neg)

end Window
end TwoLink.External.Morse.Cancellation
