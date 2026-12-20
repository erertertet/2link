module

public import TwoLink.External.MorseOrderBlend

/-!
# Gluing two descending masks across a regular level
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}
variable {b e : X → ℝ}
variable {a c d : ℝ} {U : Set ℝ}

open Real

lemma ramp {s t : ℝ} (h : s < t) : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Monotone u ∧
    (∀ r, u r ∈ Icc 0 1) ∧ (∀ r ≤ s, ∀ᶠ z in 𝓝 r, u z = 0) ∧
    (∀ r ≥ t, ∀ᶠ z in 𝓝 r, u z = 1) := by
  let δ := (t-s)/3
  have hd : 0 < δ := by dsimp [δ]; linarith
  let u := fun z => smoothTransition ((z-s-δ)/δ)
  refine ⟨u,smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).sub
    contDiff_const).div_const _),?_,fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    ?_,?_⟩
  · intro x y he
    exact smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub (sub_le_sub he le_rfl) le_rfl) hd.le)
  · intro r hr
    filter_upwards [gt_mem_nhds (show r < s+δ by linarith)] with z hz
    exact smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  intro r hr
  filter_upwards [lt_mem_nhds (show s+2*δ < r by dsimp [δ]; linarith)] with z hz
  exact smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

namespace Mask

variable (M : Mask n f (Icc a d)) (N : Mask n f (Ici c))

theorem glue (hf : Smooth n f) (hk : IsCompact (f ⁻¹' Icc c d))
    (h : c < d) (hp : ∀ y, f y = c → FitsAt M.w N.w y) :
    ∃ O : Mask n f (Ici a),
      (∀ z, f z ≤ c → O.w =ᶠ[𝓝 z] M.w) ∧
      (∀ z, d ≤ f z → O.w =ᶠ[𝓝 z] N.w) := by
  obtain ⟨t,ht,ht'⟩ := FitsAt.extend_band hf.continuous hk h hp
  obtain ⟨u,hs,hm,hu,h₀,h₁⟩ := ramp ht.1
  let w := blend u f M.w N.w
  have hL (z : X) (hz : f z ≤ c) : w =ᶠ[𝓝 z] M.w := by
    filter_upwards [hf.continuous.continuousAt.eventually (h₀ _ hz)] with y hy
    simp [w,blend,hy]
  have hR (z : X) (hz : t ≤ f z) : w =ᶠ[𝓝 z] N.w := by
    filter_upwards [hf.continuous.continuousAt.eventually (h₁ _ hz)] with y hy
    simp [w,blend,hy]
  refine ⟨⟨w,fun x => blend_bound (hu _) (M.bound _) (N.bound _),?_,?_⟩,hL,
    fun z hz => hR z (ht.2.le.trans hz)⟩
  · intro z hz
    rcases le_or_gt (f z) c with h₀|h₀
    · exact (M.smooth _ ⟨hz,h₀.trans h.le⟩).congr_of_eventuallyEq (hL _ h₀)
    rcases le_or_gt t (f z) with h₁|h₁
    · exact (N.smooth _ h₀.le).congr_of_eventuallyEq (hR _ h₁)
    exact blend_smooth hs hf (M.smooth _ ⟨hz,(h₁.trans ht.2).le⟩) (N.smooth _ h₀.le)
  intro z hz hn
  rcases le_or_gt (f z) c with h₀|h₀
  · exact (M.down _ ⟨hz,h₀.trans h.le⟩ hn).congr (hL _ h₀)
  rcases le_or_gt t (f z) with h₁|h₁
  · exact (N.down _ h₀.le hn).congr (hR _ h₁)
  exact (ht' _ ⟨h₀.le,h₁.le⟩).descends hs hm (hu _) (M.bound _) (N.bound _)
    (M.down _ ⟨hz,(h₁.trans ht.2).le⟩ hn) (N.down _ h₀.le hn)

end Mask
end TwoLink.External.Morse
