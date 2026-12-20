module

public import TwoLink.External.MilnorCover
public import TwoLink.External.LocalTransport

/-!
# Local labels for a path transport

Choose one row of the universal space for each chart of a countable cover.
The weight in a row records distance to the complement of the chart.
Parallel transport of a chosen label determines that row wherever the
weight is nonzero. No continuous choice of paths is required.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Set Filter Topology
open scoped Classical unitInterval

variable {X P : Type} [TopologicalSpace X] [Group P]

structure Rows (T : VK.Transport X P) where
  w : ℕ → C(X,ℝ)
  label : ℕ → X → P
  cover : ∀ x, ∃ n, w n x ≠ 0
  parallel : ∀ n {x y : X} (p : Path x y), (∀ t, w n (p t) ≠ 0) →
    label n y = T.val p * label n x

theorem labels (T : VK.Transport X P) {U : Set X} (hs : IsSimplyConnected U) :
    ∃ a : X → P, ∀ {x y : X} (p : Path x y), range p ⊆ U → a y = T.val p * a x := by
  obtain ⟨z,hz⟩ := hs.isPathConnected.nonempty
  choose r hr using fun (x : X) (hx : x ∈ U) => hs.isPathConnected.joinedIn z hz x hx
  refine ⟨fun x => if h : x ∈ U then T.val (r x h) else 1, ?_⟩
  intro x y p hp
  have hx := hp ⟨0,p.source⟩
  have hy := hp ⟨1,p.target⟩
  simp only [dite_eq_left hx,dite_eq_left hy]
  rw [← T.trans]
  apply T.homotopic
  apply Path.Homotopic.Quotient.eq.mp
  apply paths_in_chart hs
  · exact range_subset_iff.mpr (hr y hy)
  rw [Path.trans_range]
  exact union_subset (range_subset_iff.mpr (hr x hx)) hp

section Construction

variable {Y : Type} [MetricSpace Y]

theorem weight {U : Set Y} (ho : IsOpen U) : ∃ f : C(Y,ℝ), ∀ y, f y ≠ 0 ↔ y ∈ U := by
  by_cases h : Uᶜ.Nonempty
  · refine ⟨⟨_,Metric.continuous_infDist_pt Uᶜ⟩,fun y => ?_⟩
    change Metric.infDist y Uᶜ ≠ 0 ↔ _
    rw [Ne,← ho.isClosed_compl.mem_iff_infDist_zero h,Set.notMem_compl_iff]
  have he : U = univ := eq_univ_of_forall fun y => by_contra fun hy => h ⟨y,hy⟩
  exact ⟨.const _ 1,by simp [he]⟩

theorem rows [Nonempty Y] [SecondCountableTopology Y] (T : VK.Transport Y P)
    (h : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ IsSimplyConnected U) : Nonempty (Rows T) := by
  choose V ho hv hs using h
  obtain ⟨s,hc,hu⟩ := isLindelof_univ.elim_countable_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x,hv x⟩)
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hu (mem_univ y))
  obtain ⟨v,rfl⟩ := hc.exists_eq_range ⟨j,hj⟩
  choose w hw using fun n => weight (ho (v n))
  choose a ha using fun n => labels T (hs (v n))
  refine ⟨⟨w,a,?_,?_⟩⟩
  · intro x
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := mem_iUnion₂.mp (hu (mem_univ x))
    exact ⟨i,(hw i x).mpr hi⟩
  intro n x y p hp
  exact ha n p (range_subset_iff.mpr fun t => (hw n _).mp (hp t))

end Construction

namespace Rows

variable {T : VK.Transport X P} (R : Rows T)

def point (x : X) : Total P :=
  ⟨fun n g => if R.label n x = g then R.w n x else 0,by
    constructor
    · intro n g h hg hh
      simp only [ne_eq,ite_eq_right_iff,not_imp] at hg hh
      exact hg.1.symm.trans hh.1
    obtain ⟨n,hn⟩ := R.cover x
    exact ⟨n,R.label n x,by simpa⟩⟩

lemma coord (x : X) (n : ℕ) (g k : P) :
    (g • R.point x).val n k = if g * R.label n x = k then R.w n x else 0 := by
  rw [smul_coord]
  simp only [point,eq_inv_mul_iff_mul_eq]

end Rows
end TwoLink.External.Milnor
