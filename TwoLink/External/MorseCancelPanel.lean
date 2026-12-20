module

public import TwoLink.External.MorseCancelData
public import TwoLink.External.MorseOrderDirection

/-!
# Checking a regular replacement on successive closed strips

Nonzero derivatives are witnessed by smooth test curves. They may
therefore be tested before composing with a coordinate chart.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  {f : X → ℝ} {a b : ℝ}
  {c d u v : ℝ} {x : X}

namespace Cancellation

def Slope (n : ℕ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (E n) Y]
    (f : Y → ℝ) (y : Y) : Prop :=
  ∃ p : ℝ → Y, p 0 = y ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) ∞ p 0 ∧
    ∃ t ≠ 0, HasDerivAt (f ∘ p) t 0

namespace Slope

variable {g : X → ℝ}

lemma congr (h : Slope 3 f x) (he : g =ᶠ[𝓝 x] f) : Slope 3 g x := by
  obtain ⟨p,rfl,hp,t,ht,hd⟩ := h
  exact ⟨p,rfl,hp,t,ht,hd.congr_of_eventuallyEq (hp.continuousAt.eventually he)⟩

lemma regular (h : Slope 3 f x) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f x) :
    ¬ Critical 3 f x := by
  obtain ⟨p,rfl,hp,t,ht,hd⟩ := h
  intro hc
  have he := mvfderiv_comp 0 (hf.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  rw [show mvfderiv (𝓡 3) f (p 0) = 0 from hc,ContinuousLinearMap.zero_comp,
    mvfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at he
  have hv := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1)
  exact ht (by simpa using hv)

lemma of_regular [IsManifold (𝓡 3) ∞ X] (hf : Smooth 3 f) (hx : ¬ Critical 3 f x) :
    Slope 3 f x := by
  obtain ⟨L⟩ := Direction.of_regular hf hx
  exact ⟨_,L.zero,L.smooth,_,one_ne_zero,L.deriv⟩

end Slope

structure Panel (f : X → ℝ) (a b u v : ℝ) where
  g : X → ℝ
  smooth : ∀ x, f x ∈ Icc a b → ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ g x
  slope : ∀ x, f x ∈ Icc a b → Slope 3 g x
  range : ∀ x, f x ∈ Icc a b → g x ∈ Icc u v

namespace Panel

variable (P : Panel f a b u v) (Q : Panel f b c u v)

def join (x : X) := if f x ≤ b then P.g x else Q.g x

lemma join_left (hf : Smooth 3 f) (h : ∀ z, f z = b → P.g =ᶠ[𝓝 z] Q.g)
    (hx : f x ≤ b) : P.join Q =ᶠ[𝓝 x] P.g := by
  rcases hx.eq_or_lt with he|he
  · filter_upwards [h x he] with z hz
    simp [join,hz]
  filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds he)] with z hz
  exact ite_eq_left (le_of_lt hz)

lemma join_right (hf : Smooth 3 f) (h : ∀ z, f z = b → P.g =ᶠ[𝓝 z] Q.g)
    (hx : b ≤ f x) : P.join Q =ᶠ[𝓝 x] Q.g := by
  rcases hx.eq_or_lt with he|he
  · filter_upwards [h x he.symm] with z hz
    simp [join,hz]
  filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds he)] with z hz
  exact ite_eq_right (not_le.mpr hz)

def append (hf : Smooth 3 f) (h : ∀ z, f z = b → P.g =ᶠ[𝓝 z] Q.g) :
    Panel f a c u v where
  g := P.join Q
  smooth z hz := by
    rcases le_total (f z) b with hl|hr
    · exact (P.smooth _ ⟨hz.1,hl⟩).congr_of_eventuallyEq (P.join_left Q hf h hl)
    exact (Q.smooth _ ⟨hr,hz.2⟩).congr_of_eventuallyEq (P.join_right Q hf h hr)
  slope z hz := by
    rcases le_total (f z) b with hl|hr
    · exact (P.slope _ ⟨hz.1,hl⟩).congr (P.join_left Q hf h hl)
    exact (Q.slope _ ⟨hr,hz.2⟩).congr (P.join_right Q hf h hr)
  range z hz := by
    unfold join
    split
    · next h' => exact P.range _ ⟨hz.1,h'⟩
    next h' => exact Q.range _ ⟨le_of_not_ge h',hz.2⟩

theorem replace (M : Panel f a b a b) (hf : Smooth 3 f)
    (he : ∀ z, f z = a ∨ f z = b → M.g =ᶠ[𝓝 z] f) : Nonempty (Replacement f a b) := by
  classical
  let g (z : X) := if f z ∈ Icc a b then M.g z else f z
  have hi (z : X) (hz : f z ∈ Icc a b) : g =ᶠ[𝓝 z] M.g := by
    by_cases h : f z = a ∨ f z = b
    · filter_upwards [he z h] with y hy
      simp [g,hy]
    have ht : f z ∈ Ioo a b := ⟨hz.1.lt_of_ne (fun h' => h (.inl h'.symm)),
      hz.2.lt_of_ne (fun h' => h (.inr h'))⟩
    filter_upwards [hf.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem ht)]
      with y hy
    exact ite_eq_left (Ioo_subset_Icc_self hy)
  have hs : Smooth 3 g := by
    intro z
    by_cases hz : f z ∈ Icc a b
    · exact (M.smooth _ hz).congr_of_eventuallyEq (hi z hz)
    apply (hf z).congr_of_eventuallyEq
    filter_upwards [hf.continuous.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.eventually_mem hz)] with y hy
    exact ite_eq_right hy
  exact ⟨⟨g,hs,fun _ h => ite_eq_right h,fun y hy => (hi y hy).self_of_nhds.symm ▸ M.range y hy,
    fun y hy => ((M.slope _ hy).congr (hi y hy)).regular (hs y)⟩⟩

end Panel
end Cancellation
end TwoLink.External.Morse
