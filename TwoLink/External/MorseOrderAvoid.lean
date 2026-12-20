module

public import TwoLink.External.MorseOrderLower

/-!
# Avoiding finitely many points above a positive-index critical point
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

variable {K : Set X}

private lemma small_offset {k : ℕ} (hk : 0 < k) (hd : 0 < d) {F : Set (E k)}
    (hF : F.Finite) : ∃ q : E k, ‖q‖^2 < d/4 ∧ q ∉ F := by
  let : NeZero k := ⟨hk.ne'⟩
  have h₀ : (0 : E k) ∈ (F \ {0})ᶜ := fun h => h.2 rfl
  have hs : ∀ᶠ q in 𝓝 (0:E k), ‖q‖^2 < d/4 ∧ q ∉ F \ {0} :=
    ((continuous_norm.pow 2).continuousAt.eventually
      (gt_mem_nhds (by simp; positivity : ‖(0:E k)‖^2 < d/4))).and
        (hF.sdiff.isClosed.isOpen_compl.eventually_mem h₀)
  obtain ⟨q,hn,hq,hq'⟩ := ((show ∀ᶠ q in 𝓝[≠] (0:E k), q ≠ 0 from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨q,hq,fun h => hq' ⟨h,hn⟩⟩

lemma offset (hi : 0 < N.index) (hd : 0 < d) (hk : K.Finite)
    (hK : ∀ y ∈ K, f y = f x+d/2) :
    ∃ w : ℝ → E N.index, ContDiff ℝ ∞ w ∧
      (∀ t ≤ f x, ∀ᶠ s in 𝓝 t, w s = 0) ∧ (∀ t, ‖w t‖^2 ≤ d/4) ∧
      (∀ y ∈ K, 0 < ‖(N.e y).1 - w (f y)‖^2) := by
  obtain ⟨q,hq,hq'⟩ := small_offset hi hd (hk.image (fun y => (N.e y).1))
  obtain ⟨u,hs,_,hb,h₀,h₁⟩ := ramp (show f x < f x+d/2 from lt_add_of_pos_right _ (half_pos hd))
  refine ⟨fun t => u t • q,hs.smul contDiff_const,?_,?_,?_⟩
  · intro t ht
    filter_upwards [h₀ _ ht] with r hr
    rw [hr,zero_smul]
  · intro t
    have hm : ‖u t • q‖ ≤ ‖q‖ :=
      (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]; exact (hb t).2))
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm).trans hq.le
  intro y hy
  dsimp only
  rw [(h₁ _ (hK _ hy).ge).self_of_nhds,one_smul]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun he => hq' ⟨y,hy,he⟩)))

variable [T2Space X] [IsManifold (𝓡 n) ∞ X]

theorem lower_fit (hi : 0 < N.index) (hf : Smooth n f) (hd : N.Fits (4*d))
    (hk : K.Finite) (hK : ∀ y ∈ K, f y = f x+d/2) :
    ∃ M : Mask n f (Icc (f x-d) (f x+d)), (∀ᶠ z in 𝓝 x, M.w z = 0) ∧
      (∀ y ∈ K, ∀ᶠ z in 𝓝 y, M.w z = 1) := by
  have hp : 0 < d := by linarith [hd.1]
  obtain ⟨w,hw,h₀,hb,hm⟩ := N.offset hi hp hk hK
  have hδ : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ y ∈ K, 2*δ < ‖(N.e y).1 - w (f y)‖^2 := by
    apply (eventually_all_finite hk).mpr
    intro y hy
    have h : Continuous (fun δ : ℝ => 2*δ) := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (show 2*0 < ‖(N.e y).1 - w (f y)‖^2
      by simpa using hm _ hy))
  obtain ⟨δ,hδ,hk'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (d/8) from
    Ioo_mem_nhdsGT (by positivity)).and (hδ.filter_mono nhdsWithin_le_nhds)).exists
  have hs : 2*δ ≤ d/4 := by linarith [hδ.2]
  refine ⟨N.lowerMask hf hd hw h₀ hb hδ.1 hs,N.lower_at hf hw
    (h₀ _ le_rfl).self_of_nhds hδ.1,?_⟩
  intro y hy
  by_cases ha : y ∈ N.buffer d
  · have he := N.buffer_subset hd ha
    filter_upwards [N.lower_eq w δ he,(N.lower_smooth hw hf he).continuousAt.eventually
      (lt_mem_nhds (hk' _ hy))] with z hz ht
    change N.lowerWeight w δ z = 1
    exact hz.trans (rise_one hδ.1 (le_of_lt ht))
  exact N.lower_off hf hd hb hδ.1 hs (by rw [hK _ hy]; linarith) ha

end Normal
end TwoLink.External.Morse
