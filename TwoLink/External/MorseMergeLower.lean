module

public import TwoLink.External.MorseMergeCritical
public import TwoLink.External.MorseOrderAdjacent

/-!
# Lowering a first contact

The scalar drop is increasing after subtraction from the identity.
Consequently, the strict sublevel of the new contact height lies
in the old strict sublevel. This lets one keep the two sides when
lowering the contact point past an intervening critical value.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold

variable {X : Type} [TopologicalSpace X] {n : ℕ} [ChartedSpace (E n) X]
    {f g : X → ℝ} {x y : X} {r : ℝ} {V K : Set X}

lemma drop_bound {a : ℝ} (M : Mask n f (Ici a)) (D : Drop a r (f y))
    (z : X) (hz : f y ≤ f z) : r ≤ M.apply D z := by
  have h : f y-D.D (f y) ≤ f z-D.D (f z) := D.strict.monotone hz
  rw [D.high.self_of_nhds,sub_sub_cancel] at h
  exact h.trans (sub_le_sub le_rfl (mul_le_of_le_one_left (D.nonneg _) (M.bound _).2))

variable [IsManifold (𝓡 n) ∞ X]

lemma Contact.lower (C : Contact f K x y V) (R : Revalue n f g y r)
    (hm : Critical n f x) (hr : f x < r)
    (hs : below g (g y) ⊆ below f (f y)) :
    Contact g K x y (V ∩ below g (g y)) := by
  have hxy : x ≠ y := fun he => (show f x < f y from C.sub C.mem).ne (congrArg f he)
  have ho := below_open R.smooth.continuous (g y)
  obtain ⟨U,hU,hO,hY⟩ := mem_nhds_iff.mp R.at_point
  have hh (z : X) (hz : z ∈ U) (hf : z ∈ below f (f y)) : z ∈ below g (g y) := by
    change g z < g y
    have h : g z = f z + (r - f y) := hU hz
    rw [h,R.value]
    linarith [show f z < f y from hf]
  refine ⟨⟨C.left.inter ho,?_,inter_subset_right,?_,?_⟩,
    ⟨C.mem,?_⟩,inter_subset_left.trans C.inside,?_⟩
  · have h : below g (g y) \ (V ∩ below g (g y)) =
        (below f (f y) \ V) ∩ below g (g y) := by
      ext z
      exact ⟨fun ⟨hz,hn⟩ => ⟨⟨hs hz,fun hv => hn ⟨hv,hz⟩⟩,hz⟩,
        fun ⟨ha,hb⟩ => ⟨hb,fun hv => ha.2 hv.1⟩⟩
    rw [h]
    exact C.right.inter ho
  · apply mem_closure_iff.mpr
    intro W hw hy
    obtain ⟨z,⟨hz,hz'⟩,hv⟩ := mem_closure_iff.mp C.touchLeft (W ∩ U) (hw.inter hO) ⟨hy,hY⟩
    exact ⟨z,hz,hv,hh z hz' (C.sub hv)⟩
  · apply mem_closure_iff.mpr
    intro W hw hy
    obtain ⟨z,⟨hz,hz'⟩,hv,hn⟩ := mem_closure_iff.mp C.touchRight (W ∩ U) (hw.inter hO) ⟨hy,hY⟩
    exact ⟨z,hz,hh z hz' hv,fun h => hn h.1⟩
  · change g x < g y
    rw [R.value,(R.elsewhere _ hm hxy).self_of_nhds]
    exact hr
  intro z hz hg
  have hc := (R.critical z).mp (minimum_critical R.smooth hg)
  have he := R.elsewhere _ hc (fun h => (show g z < g y from hz.2).ne (congrArg g h))
  apply C.unique z hz.1
  filter_upwards [he,hg] with w hw h using he.self_of_nhds.ge.trans (h.trans_eq hw)

variable [T2Space X] [SecondCountableTopology X]

theorem lower_past (L : Normal n f x) (U : Normal n f y) (hf : Smooth n f)
    (hi : 0 < L.index) (hj : U.index = 1) (hs : f x < f y) {p : ℝ} (hp : 0 < p)
    (hk : IsCompact (f ⁻¹' Icc (f x-p) (f y+p)))
    (hu : ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-p) (hb : f y+p < 1) :
    ∃ r ∈ Ioo (f x-p) (f x), ∃ g, Revalue n f g y r ∧
      (∀ z, f z ≤ f x-p → g z = f z) ∧ below g (g y) ⊆ below f (f y) := by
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
  have h₄ : 0 < d := by dsimp [d];linarith [hd.1]
  have h₅ : 0 < e := by dsimp [e];linarith [he.1]
  have hr (z : X) (hz : f z ∈ Ioo (f x) (f y)) : ¬ Critical n f z := by
    intro hc
    rcases hu _ ⟨by linarith [hz.1],by linarith [hz.2]⟩ hc with hx|hy
    · exact hz.1.ne (congrArg f hx.symm)
    exact hz.2.ne (congrArg f hy)
  have hL : L.Fits (4*d) := by rwa [show 4*d = D by dsimp [d];ring]
  have hU : U.Fits (4*e) := by rwa [show 4*e = E by dsimp [e];ring]
  have hc := hk.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
    (preimage_mono (Icc_subset_Icc h₁.le h₂.le))
  obtain ⟨M,hM,hM',hE'⟩ := L.routing U hf hi hj hL hU h₃ hc hr
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (sub_lt_self (f x) h₄)
  obtain ⟨T⟩ := Drop.exists_drop hr₁ (hr₂.trans hs)
  have R : Revalue n f (M.apply T) y r := by
    refine M.revalue T hf (ha.trans h₁) hM' ?_ ⟨_,h₂.trans hb,hE'⟩
    intro z hz hcz hn
    rcases le_or_gt (f z) (f y+e) with hl|hl
    · exact (Or.resolve_right (hu _ ⟨h₁.le.trans hz,hl.trans h₂.le⟩ hcz) hn).symm ▸ hM
    filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds hl)]
      with w hw using hE' _ (le_of_lt hw)
  refine ⟨r,⟨h₁.trans hr₁,hr₂⟩,_,R,fun z hz => by simp [Mask.apply,T.low _ (hz.trans h₁.le)],?_⟩
  intro z hz
  exact lt_of_not_ge fun hn => (show M.apply T z < M.apply T y from hz).not_ge
    (R.value.trans_le (drop_bound M T z hn))

end TwoLink.External.Morse.Merge
