module

public import TwoLink.External.SurgeryMark

/-!
# Extending maps by a prescribed map of a replacement handle

Agreement with the original map is required only outside the unit
cylinder. In particular the map on the belt sphere need not be constant.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Tube

open Set Metric Filter Topology
open scoped Topology Classical

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space X] {p q : ℕ}

structure Replacement (T : Tube X p q) (f : C(X,Z)) where
  g : C(Patch q p,Z)
  agree : ∀ z : Patch p q, 1 ≤ ‖z.2‖ → g (flip z) = f (T.map z)

namespace Replacement

variable {T : Tube X p q} {f : C(X,Z)} (R : T.Replacement f)

def adjust (x : T.old) : Z :=
  if x ∈ T.exchange.source then R.g (T.exchange x) else f x.val

lemma adjust_eq (x : T.old) (hx : x ∈ T.exchange.source) :
    R.adjust x = R.g (T.exchange x) := by rw [adjust,ite_eq_left hx]

lemma adjust_map (z : Patch p q) (h : T.map z ∈ T.old) :
    R.adjust ⟨T.map z,h⟩ = R.g (flip z) := by
  rw [R.adjust_eq _ (T.source.mpr (mem_range_self z)),T.exchange_map]

lemma adjust_away (x : T.old) (hx : x.val ∉ T.inner) : R.adjust x = f x.val := by
  by_cases h : x ∈ T.exchange.source
  · obtain ⟨z,hz⟩ := T.source.mp h
    have hv : 1 ≤ ‖z.2‖ := le_of_not_gt fun h => hx ⟨z,⟨mem_univ _,mem_ball_zero_iff.mpr h⟩,hz⟩
    rw [R.adjust_eq x h,T.exchange_eq,← hz,T.coord_left,R.agree z hv]
  rw [adjust,ite_eq_right h]

lemma adjust_continuous : Continuous R.adjust := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ T.exchange.source
  · apply (R.g.continuous.continuousAt.comp (T.exchange.continuousAt h)).congr_of_eventuallyEq
    filter_upwards [T.exchange.open_source.mem_nhds h] with y hy
    exact R.adjust_eq y hy
  have hn : x.val ∈ (T.map '' (univ ×ˢ closedBall 0 1))ᶜ :=
    fun ⟨z,_,hz⟩ => h (T.source.mpr ⟨z,hz⟩)
  apply (f.continuous.comp continuous_subtypeVal).continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    ((T.closed_cylinder 1).isOpen_compl.eventually_mem hn)] with y hy
  exact R.adjust_away y fun he => hy
    (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) he)

def extend : C(T.Result,Z) :=
  ⟨_,OpenJoin.descend_continuous T.exchange R.adjust_continuous R.g.continuous R.adjust_eq⟩

lemma keep (x : T.old) : R.extend (T.keep x) = R.adjust x := rfl

lemma insert (z : Patch q p) : R.extend (T.insert z) = R.g z :=
  OpenJoin.descend_right T.exchange R.adjust_eq z

lemma transfer {x : X} (hx : x ∉ T.inner) : R.extend (T.transfer x) = f x := by
  rw [T.transfer_eq (T.outer_old hx),R.keep]
  exact R.adjust_away _ hx

lemma frontier_eq {S : Set X} (hs : ∀ z, T.map z ∈ S) {x : X} (hx : x ∈ frontier S) :
    R.extend (T.transfer x) = f x := by
  apply R.transfer
  rintro ⟨z,_,rfl⟩
  exact hx.2 (T.map_interior hs z)

end Replacement

end TwoLink.External.SurgerySpace.Tube
