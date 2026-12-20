module

public import TwoLink.External.MorseRimHeight

/-!
# Changing one critical value

Recording the germ, rather than just preserving the critical locus,
retains the Morse index and all chosen local coordinates on smaller charts.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

lemma Normal.of_germ (N : Normal n f x) (he : ∀ᶠ y in 𝓝 x, g y = f y + r) :
    ∃ M : Normal n g x, M.index = N.index := by
  let U := {y | g y = f y + r}
  let e := N.e.toOpenPartialHomeomorph.restr U
  let D : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,ModelSpace n N.index) X (ModelSpace n N.index) ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      N.e.contMDiffOn_toFun.mono (by
        unfold e
        rw [OpenPartialHomeomorph.restr_source]
        exact inter_subset_left),
      N.e.symm.contMDiffOn_toFun.mono (by
        change e.target ⊆ N.e.target
        unfold e
        rw [OpenPartialHomeomorph.restr_target]
        exact inter_subset_left)⟩
  have hs : D.source = N.e.source ∩ interior U :=
    OpenPartialHomeomorph.restr_source _ _
  refine ⟨⟨N.index,N.le,D,hs.symm ▸ ⟨N.mem,mem_interior_iff_mem_nhds.mpr he⟩,N.zero,?_⟩,rfl⟩
  intro z hz
  rw [hs] at hz
  have hh : g z = f z + r := interior_subset hz.2
  change g z = g x + ‖(N.e z).2‖^2 - ‖(N.e z).1‖^2
  rw [hh,he.self_of_nhds,N.formula _ hz.1]
  ring

structure Revalue (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f g : X → ℝ) (x : X) (r : ℝ) : Prop where
  smooth : Smooth n g
  critical : ∀ y, Critical n g y ↔ Critical n f y
  at_point : ∀ᶠ z in 𝓝 x, g z = f z + (r - f x)
  elsewhere : ∀ y, Critical n f y → y ≠ x → g =ᶠ[𝓝 y] f
  pos : ∀ y, 0 < f y → 0 < g y
  small : ∀ y, f y < 1 → g y < 1
  fixed : ∃ a < 1, ∀ y, a ≤ f y → g y = f y

namespace Revalue

variable (R : Revalue n f g x r)
include R

lemma value : g x = r := by rw [R.at_point.self_of_nhds,add_sub_cancel]

lemma germ (hy : Critical n f y) : ∃ c : ℝ, ∀ᶠ z in 𝓝 y, g z = f z + c := by
  by_cases h : y = x
  · subst y
    exact ⟨_,R.at_point⟩
  exact ⟨0,by simp only [add_zero]; exact R.elsewhere _ hy h⟩

lemma retains (hy : Critical n f y) (N : Normal n f y) : ∃ M : Normal n g y, M.index = N.index := by
  obtain ⟨_,hc⟩ := R.germ hy
  exact N.of_germ hc

lemma locus (K : Set X) : points n g K = points n f K := by
  ext y
  exact and_congr_right fun _ => R.critical y

lemma morse {K : Set X} (h : MorseOn n f K) : MorseOn n g K := by
  intro y hy
  rw [R.locus] at hy
  obtain ⟨_,hc⟩ := R.germ hy.2
  exact (h _ hy).congr hc

lemma separates {K : Set X} (hi : InjOn f (points n f K))
    (hn : ∀ y ∈ points n f K, y ≠ x → f y ≠ r) : InjOn g (points n g K) := by
  rw [R.locus]
  intro z hz y hy he
  by_cases h : z = x
  · subst z
    by_contra h'
    rw [R.value,(R.elsewhere _ hy.2 (Ne.symm h')).self_of_nhds] at he
    exact hn _ hy (Ne.symm h') he.symm
  rw [(R.elsewhere _ hz.2 h).self_of_nhds] at he
  by_cases h' : y = x
  · subst y
    rw [R.value] at he
    exact (hn _ hz h he).elim
  rw [(R.elsewhere _ hy.2 h').self_of_nhds] at he
  exact hi hz hy he

end Revalue
end TwoLink.External.Morse

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Morse

variable {B : FibreBody} (H : B.Height) {x : B.X} {r : ℝ} {g : B.X → ℝ}

def retune (R : Revalue 3 H.f g x r)
    (hn : ∀ y ∈ points 3 H.f B.K, y ≠ x → H.f y ≠ r) : B.Height where
  f := g
  smooth := R.smooth
  pos y := R.pos y (H.pos y)
  mem y := by
    rw [H.mem]
    by_cases hy : H.f y < 1
    · exact iff_of_true hy.le (R.small _ hy).le
    obtain ⟨a,ha,he⟩ := R.fixed
    rw [he _ (ha.le.trans (le_of_not_gt hy))]
  interior y := by
    rw [H.interior]
    by_cases hy : H.f y < 1
    · exact iff_of_true hy (R.small _ hy)
    obtain ⟨a,ha,he⟩ := R.fixed
    rw [he _ (ha.le.trans (le_of_not_gt hy))]
  rim := by
    obtain ⟨a,ha,he⟩ := R.fixed
    filter_upwards [H.rim,gt_mem_nhds (sub_pos.mpr ha)] with t h ht w
    rw [he _ (by rw [h]; linarith),h]
  morse := R.morse H.morse
  finite := by rw [R.locus]; exact H.finite
  distinct := R.separates H.distinct hn

end TwoLink.External.FibreBody.Height
