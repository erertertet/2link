module

public import TwoLink.External.ConnectThicken

/-!
# Replacing a marked map inside a coordinate chart

The replacement is given on an arbitrary subspace of the chart
and agrees with the old map off a compact set in its interior.
No separation condition is needed on the target.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology
open Set Function Metric Filter

variable {D X Y : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {K S : Set D}

theorem paste_chart (e : OpenPartialHomeomorph D X) (hk : IsCompact K)
    (hs : K ⊆ interior S) (hu : S ⊆ e.source) (f : C(X,Y)) (g : C(S,Y))
    (he : ∀ x : S, x.val ∉ K → g x = f (e x.val)) :
    ∃ F : C(X,Y), (∀ x : S, F (e x.val) = g x) ∧
      ∀ x ∉ e '' K, F x = f x := by
  classical
  let F (x : X) := if h : e.symm x ∈ S ∧ x ∈ e.target then g ⟨e.symm x,h.1⟩ else f x
  have hg (x : S) : F (e x.val) = g x := by
    have hh := hu x.property
    have hm : e.symm (e x.val) ∈ S ∧ e x.val ∈ e.target := by
      rw [e.left_inv hh]
      exact ⟨x.property,e.map_source hh⟩
    unfold F
    rw [dite_eq_left hm]
    exact congrArg g (Subtype.ext (e.left_inv hh))
  have hf (x : X) (hx : x ∉ e '' K) : F x = f x := by
    unfold F
    split
    · rename_i h
      have hn : e.symm x ∉ K := fun hk => hx ⟨_,hk,e.right_inv h.2⟩
      exact (he ⟨_,h.1⟩ hn).trans (congrArg f (e.right_inv h.2))
    rfl
  refine ⟨⟨F,continuous_iff_continuousAt.mpr ?_⟩,hg,hf⟩
  intro x
  by_cases hx : x ∈ e '' K
  · obtain ⟨u,hu',rfl⟩ := hx
    have he' : u ∈ e.source := hu (interior_subset (hs hu'))
    have hh : ContinuousOn (F ∘ e) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr (fun x => (hg x).symm)
    have ht := e.map_source he'
    have hc : ContinuousAt (F ∘ e) (e.symm (e u)) := by
      rw [e.left_inv he']
      exact hh.continuousAt (mem_interior_iff_mem_nhds.mp (hs hu'))
    apply (hc.comp (e.symm.continuousAt ht)).congr
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact congrArg F (e.right_inv hz)
  have hsub : K ⊆ e.source := hs.trans (interior_subset.trans hu)
  have hC := (hk.image_of_continuousOn (e.continuousOn.mono hsub)).isClosed
  apply f.continuous.continuousAt.congr
  filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
  exact (hf y hy).symm

end TwoLink.External.Meridian.Connect
