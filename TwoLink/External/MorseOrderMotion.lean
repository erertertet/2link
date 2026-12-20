module

public import TwoLink.External.MorseOrderTransport
public import TwoLink.External.MorseHandleCut

/-!
# Local height directions in a Morse chart

Away from the positive-axis zero set, the negative coordinates may
move along any prescribed smooth path as the height increases by t.
When a negative coordinate is nonzero we may instead leave the positive
coordinates fixed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

open Hyperbola

namespace Normal

variable (N : Normal n f x) {d : ℝ}

private lemma scale_sq {k : ℕ} {v : E k} (hv : v ≠ 0) {h : ℝ → ℝ}
    (he : h 0 = ‖v‖^2) (hs : ContDiffAt ℝ ∞ h 0) :
    ∃ p : ℝ → E k, ContDiffAt ℝ ∞ p 0 ∧ p 0 = v ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ‖p t‖^2 = h t := by
  have hp := norm_pos_iff.mpr hv
  let p (t : ℝ) := (Real.sqrt (h t) / ‖v‖) • v
  refine ⟨p,((hs.sqrt (by rw [he]; positivity)).div_const _).smul contDiffAt_const,?_,?_⟩
  · simp [p,he,Real.sqrt_sq hp.le,hp.ne']
  filter_upwards [hs.continuousAt.eventually
    (lt_mem_nhds (show 0 < h 0 by rw [he]; positivity))] with t ht
  dsimp only [p]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ hp.ne',Real.sq_sqrt (le_of_lt ht)]

lemma path (hy : y ∈ N.e.source) {p : ℝ → ModelSpace n N.index}
    (hp : ContDiffAt ℝ ∞ p 0) (he : p 0 = N.e y)
    (hh : ∀ᶠ t in 𝓝 (0:ℝ), height (p t) = height (N.e y)+t) :
    ∃ L : Direction n f y, ∀ᶠ t in 𝓝 (0:ℝ),
      L.path t ∈ N.e.source ∧ N.e (L.path t) = p t := by
  have ht : p 0 ∈ N.e.target := he.symm ▸ N.e.map_source hy
  have hn := hp.continuousAt.eventually (N.e.open_target.eventually_mem ht)
  have hs := (N.e.symm.contMDiffOn_toFun.contMDiffAt (N.e.open_target.mem_nhds ht)).comp
    0 hp.contMDiffAt
  have hz : N.e.symm (p 0) = y := by rw [he]; exact N.e.left_inv hy
  refine ⟨⟨_,hz,hs,?_⟩,hn.mono fun t h => ⟨N.e.map_target h,N.e.right_inv h⟩⟩
  filter_upwards [hn,hh] with t ht' hh'
  change f (N.e.symm (p t)) = _
  rw [N.inv_height ht',hh',N.chart_height hy]
  ring

lemma positive_motion (hy : y ∈ N.e.source) (hv : (N.e y).2 ≠ 0)
    {u : ℝ → E N.index} (hu : ContDiffAt ℝ ∞ u 0) (hu₀ : u 0 = (N.e y).1) :
    ∃ L : Direction n f y, ∀ᶠ t in 𝓝 (0:ℝ),
      L.path t ∈ N.e.source ∧ (N.e (L.path t)).1 = u t := by
  let h (t : ℝ) := height (N.e y) + t + ‖u t‖^2
  have hs : ContDiffAt ℝ ∞ h 0 :=
    (contDiffAt_const.add contDiffAt_id).add (hu.norm_sq ℝ)
  have he : h 0 = ‖(N.e y).2‖^2 := by simp [h,hu₀,height]
  obtain ⟨v,hv',hv₀,hv₁⟩ := scale_sq hv he hs
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), height (u t,v t) = height (N.e y)+t := by
    filter_upwards [hv₁] with t ht
    change ‖v t‖^2-‖u t‖^2 = _
    rw [ht]
    exact add_sub_cancel_right _ _
  obtain ⟨L,hL⟩ := N.path hy (hu.prodMk hv') (Prod.ext hu₀ hv₀) hh
  exact ⟨L,hL.mono fun _ ht => ⟨ht.1,congrArg Prod.fst ht.2⟩⟩

lemma negative_motion (hy : y ∈ N.e.source) (hu : (N.e y).1 ≠ 0) :
    ∃ L : Direction n f y, ∀ᶠ t in 𝓝 (0:ℝ),
      L.path t ∈ N.e.source ∧ (N.e (L.path t)).2 = (N.e y).2 := by
  let h (t : ℝ) := ‖(N.e y).1‖^2-t
  have hs : ContDiffAt ℝ ∞ h 0 := contDiffAt_const.sub contDiffAt_id
  obtain ⟨u,hu',hu₀,hu₁⟩ := scale_sq hu (show h 0 = _ from sub_zero _) hs
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), height (u t,(N.e y).2) = height (N.e y)+t := by
    filter_upwards [hu₁] with t ht
    change ‖(N.e y).2‖^2-‖u t‖^2 = _
    rw [ht]
    dsimp only [height,h]
    ring
  obtain ⟨L,hL⟩ := N.path hy (p := fun t => (u t,(N.e y).2))
    (hu'.prodMk contDiffAt_const) (Prod.ext hu₀ rfl) hh
  exact ⟨L,hL.mono fun _ ht => ⟨ht.1,by rw [ht.2]⟩⟩

end Normal
end TwoLink.External.Morse
