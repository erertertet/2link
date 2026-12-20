module

public import TwoLink.External.MorseOrderAvoid
public import TwoLink.External.MorseOrderFeet

/-!
# Lowering a one-handle past a positive-index critical point

Carry the finite attaching set down the regular band, route the lower
mask away from it, then glue on a cutoff at each end. The resulting
perturbation is constant in neighborhoods of both critical points.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

namespace Normal

variable [T2Space X] [IsManifold (𝓡 n) ∞ X] [SecondCountableTopology X]
  (L : Normal n f x) (U : Normal n f y) {d e : ℝ}

theorem routing (hf : Smooth n f) (hi : 0 < L.index) (hj : U.index = 1)
    (hd : L.Fits (4*d)) (he : U.Fits (4*e)) (hs : f x+d < f y-e)
    (hk : IsCompact (f ⁻¹' Icc (f x-d) (f y+e)))
    (hr : ∀ z, f z ∈ Ioo (f x) (f y) → ¬ Critical n f z) :
    ∃ M : Mask n f (Ici (f x-d)), (∀ᶠ z in 𝓝 x, M.w z = 0) ∧
      (∀ᶠ z in 𝓝 y, M.w z = 1) ∧ (∀ z, f y+e ≤ f z → M.w z = 0) := by
  have hp : 0 < d := by linarith [hd.1]
  have hq : 0 < e := by linarith [he.1]
  have compact (a b : ℝ) (ha : f x-d ≤ a) (hb : b ≤ f y+e) :
      IsCompact (f ⁻¹' Icc a b) :=
    hk.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc ha hb))
  have hc := compact (f x+d/2) (f y-e/2) (by linarith) (by linarith)
  obtain ⟨T⟩ := regular_band hf hc (fun z hz => hr z ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have hm : f y-e ∈ Icc (f x+d/2) (f y-e/2) := ⟨by linarith,by linarith⟩
  have hK := U.finite_feet hj hq.le
  have hF (z : X) (hz : z ∈ U.feet e) : f z = f y-e := hz.2.1
  have hT (z : X) (hz : z ∈ T.base '' U.feet e) : f z = f x+d/2 := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact T.base_height (by rwa [hF _ hw])
  obtain ⟨A,hA,hA'⟩ := L.lower_fit hi hf hd (hK.image T.base) hT
  obtain ⟨B,hAB,hB⟩ := T.bridge A hf hm hK.isCompact hF (fun z hz => hA' _ ⟨z,hz,rfl⟩)
  obtain ⟨C,hBC,hC,hC'⟩ := U.upper_fit hf he hB
  obtain ⟨D,hDB,hDC⟩ := B.glue C hf (compact _ _ (by linarith) (by linarith))
    (by linarith) hBC
  have hAD (z : X) (hz : f z = f x+d/2) : FitsAt A.w D.w z := by
    rcases hAB _ hz with h|h
    · exact Or.inl h
    right
    filter_upwards [hDB z (by linarith),h] with w hw hw' using hw.trans hw'
  obtain ⟨M,hMA,hMD⟩ := A.glue D hf (compact _ _ (by linarith) (by linarith))
    (by linarith) hAD
  have hMC (z : X) (hz : f y-e/2 ≤ f z) : M.w =ᶠ[𝓝 z] C.w :=
    (hMD _ (by linarith)).trans (hDC _ hz)
  refine ⟨M,?_,?_,fun z hz => (hMC z (by linarith)).self_of_nhds.trans (hC' z hz)⟩
  · filter_upwards [hMA x (by linarith),hA] with z h h' using h.trans h'
  filter_upwards [hMC y (by linarith),hC] with z h h' using h.trans h'

theorem lower_across (hf : Smooth n f) (hi : 0 < L.index) (hj : U.index = 1)
    (hd : L.Fits (4*d)) (he : U.Fits (4*e)) (hs : f x+d < f y-e)
    (hk : IsCompact (f ⁻¹' Icc (f x-d) (f y+e)))
    (hr : ∀ z, f z ∈ Icc (f x-d) (f y+e) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-d) (hb : f y+e < 1)
    (hv : r ∈ Ioo (f x-d) (f y)) :
    ∃ g, Revalue n f g y r ∧ ∀ z, f z ≤ f x-d → g z = f z := by
  have hp : 0 < d := by linarith [hd.1]
  have hq : 0 < e := by linarith [he.1]
  have reg (z : X) (hz : f z ∈ Ioo (f x) (f y)) : ¬ Critical n f z := by
    intro hc
    rcases hr _ ⟨by linarith [hz.1],by linarith [hz.2]⟩ hc with hx|hy
    · exact hz.1.ne (congrArg f hx.symm)
    exact hz.2.ne (congrArg f hy)
  obtain ⟨M,hM,hM',hE⟩ := L.routing U hf hi hj hd he hs hk reg
  obtain ⟨D⟩ := Drop.exists_drop hv.1 hv.2
  refine ⟨_,M.revalue D hf ha hM' ?_ ⟨_,hb,hE⟩,
    fun z hz => by simp [Mask.apply,D.low _ hz]⟩
  intro z hz hc hn
  rcases le_or_gt (f z) (f y+e) with hl|hl
  · exact (Or.resolve_right (hr _ ⟨hz,hl⟩ hc) hn).symm ▸ hM
  filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds hl)]
    with w hw using hE _ (le_of_lt hw)

theorem pass_lower_fixed (hf : Smooth n f) (hi : 0 < L.index) (hj : U.index = 1)
    (hs : f x < f y) {p : ℝ} (hp : 0 < p)
    (hk : IsCompact (f ⁻¹' Icc (f x-p) (f y+p)))
    (hr : ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-p) (hb : f y+p < 1) :
    ∃ q ∈ Ioo (f x-p) (f x), ∀ r ∈ Ioo q (f y), ∃ g, Revalue n f g y r ∧
      ∀ z, f z ≤ q → g z = f z := by
  have h : 0 < min p (f y-f x) := lt_min hp (sub_pos.mpr hs)
  obtain ⟨D,hD,hd⟩ := L.small_fits h
  obtain ⟨E,hE,he⟩ := U.small_fits h
  let d := D/4
  let e := E/4
  have h₁ : f x-p < f x-d := by dsimp [d]; linarith [(lt_min_iff.mp hD).1]
  have h₂ : f y+e < f y+p := by dsimp [e]; linarith [(lt_min_iff.mp hE).1]
  have h₃ : f x+d < f y-e := by
    dsimp [d,e]
    linarith [(lt_min_iff.mp hD).2,(lt_min_iff.mp hE).2]
  have hu := Icc_subset_Icc h₁.le h₂.le
  refine ⟨f x-d,⟨h₁,by dsimp [d]; linarith [hd.1]⟩,fun _ hv =>
    L.lower_across U hf hi hj ?_ ?_ h₃
      (hk.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hu))
      (fun z hz => hr z (hu hz)) (ha.trans h₁) (h₂.trans hb) hv⟩
  · rwa [show 4*d = D by dsimp [d]; ring]
  rwa [show 4*e = E by dsimp [e]; ring]

theorem pass_lower (hf : Smooth n f) (hi : 0 < L.index) (hj : U.index = 1)
    (hs : f x < f y) {p : ℝ} (hp : 0 < p)
    (hk : IsCompact (f ⁻¹' Icc (f x-p) (f y+p)))
    (hr : ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-p) (hb : f y+p < 1) :
    ∃ q ∈ Ioo (f x-p) (f x), ∀ r ∈ Ioo q (f y), ∃ g, Revalue n f g y r := by
  obtain ⟨q,hq,h⟩ := L.pass_lower_fixed U hf hi hj hs hp hk hr ha hb
  exact ⟨q,hq,fun r hc => (h r hc).imp fun _ hg => hg.1⟩

end Normal
end TwoLink.External.Morse
