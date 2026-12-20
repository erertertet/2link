module

public import TwoLink.External.ExteriorChart
public import TwoLink.External.SingularFiniteCollar
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Connectivity and finite generation from local product charts

Path connectivity of the manifold passes to a dense open subspace when
each point of the manifold has a neighborhood meeting the subspace in
a path-connected set. Contractible neighborhoods in the manifold and
local product charts supply the necessary local conditions.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open Function Set Filter Metric Topology Ambient
open scoped Topology

section

variable {X : Type} [TopologicalSpace X] {O : Set X}

theorem path_of_dense [ConnectedSpace X] (hd : Dense O)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, IsPathConnected (U ∩ O)) :
    IsPathConnected O := by
  choose U hu hc using h
  choose p hp using fun x => (hc x).nonempty
  have hjoin (x y : X) : JoinedIn O (p x) (p y) := by
    refine isPreconnected_univ.induction₂ (fun x y => JoinedIn O (p x) (p y)) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
      (mem_univ x) (mem_univ y)
    intro w _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hu w))] with z hz
    obtain ⟨a,⟨ha,hb⟩,ho⟩ := mem_closure_iff_nhds.mp (hd z) (U w ∩ U z)
      (inter_mem (mem_interior_iff_mem_nhds.mp hz) (hu z))
    exact (((hc w).joinedIn _ (hp w) a ⟨ha,ho⟩).mono inter_subset_right).trans
      (((hc z).joinedIn a ⟨hb,ho⟩ _ (hp z)).mono inter_subset_right)
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  refine ⟨p x,(hp x).2,fun y hy => (hjoin x y).trans ?_⟩
  exact ((hc y).joinedIn _ (hp y) y ⟨mem_of_mem_nhds (hu y),hy⟩).mono inter_subset_right

theorem path_of_flat [ConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (ho : IsOpen O) (h : ∀ x ∉ O, Thom.Flat O x) : IsPathConnected O := by
  apply path_of_dense
  · intro x
    by_cases hx : x ∈ O
    · exact subset_closure hx
    rw [mem_closure_iff_nhds]
    intro W hw
    obtain ⟨V,_,_,hs,_,hc,_⟩ := h x hx _ isOpen_interior (mem_interior_iff_mem_nhds.mpr hw)
    exact hc.nonempty.mono (inter_subset_inter_left _ (hs.trans interior_subset))
  intro x
  by_cases hx : x ∈ O
  · obtain ⟨V,⟨hv,hc⟩,hs⟩ := (contractible_basis x).mem_iff.mp (ho.mem_nhds hx)
    refine ⟨V,hv,?_⟩
    change V ⊆ O at hs
    rw [inter_eq_left.mpr hs]
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨V,hv,hy,_,_,hc,_⟩ := h x hx _ isOpen_univ (mem_univ _)
  exact ⟨V,hv.mem_nhds hy,hc⟩

theorem finite_of_core [TopologicalSpace.MetrizableSpace X]
    [PathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (h : HasCompactCore X) (a : X) : Group.FG (FundamentalGroup X a) := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  refine fg_of_compact_core_nhds ?_ h a
  intro x
  obtain ⟨V,⟨hv,hc⟩,_⟩ := (contractible_basis x).mem_iff.mp univ_mem
  exact ⟨V,hv,inferInstanceAs (SimplyConnectedSpace V)⟩

end

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X}

theorem finite_of_core_filling (F : V.Filling L) [PathConnectedSpace F.Outside]
    (h : HasCompactCore F.Outside) (a : F.Outside) :
    Group.FG (FundamentalGroup F.Outside a) := by
  let _ := V.hausdorff
  let _ := V.countable
  let _ : CompactSpace V.Space := isCompact_iff_compactSpace.mp V.compact
  let _ := Singular.locally_cobordism V
  let _ := (outside_open F).stronglyLocallyContractibleSpace
  have : TopologicalSpace.MetrizableSpace V.Space := inferInstance
  have : TopologicalSpace.MetrizableSpace ↥(outside F) := inferInstance
  exact finite_of_core h a

theorem path_of_flat_filling (F : V.Filling L)
    (h : ∀ x ∉ range F.inclusion, Thom.Flat (range F.inclusion) x) :
    PathConnectedSpace F.Outside := by
  let _ := V.simple
  let _ := Singular.locally_cobordism V
  rw [Thom.range_inclusion,← outside_eq] at h
  exact isPathConnected_iff_pathConnectedSpace.mp (path_of_flat (outside_open F) h)

theorem flat (F : V.Filling L) (p : V.Space) (hp : p ∉ range F.inclusion) :
    Thom.Flat (range F.inclusion) p := by
  rw [Thom.range_inclusion,mem_preimage] at hp
  have hm : p.val ∈ ⋃ i, F.disk i '' closedBall (0 : E 3) 1 := not_not.mp hp
  obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hm
  obtain rfl : Thom.point F i u hu = p := Subtype.ext he
  rcases (mem_closedBall.mp hu).lt_or_eq with h | h
  · exact Thom.interior_flat (i := i) F (mem_ball.mpr h)
  · obtain ⟨B⟩ := boundary_model F i ⟨u,mem_sphere.mpr h⟩
    rw [Thom.range_inclusion]
    exact B.flat

theorem path_connected (F : V.Filling L) : PathConnectedSpace F.Outside :=
  path_of_flat_filling F (flat F)

theorem fg (F : V.Filling L) (a : F.Outside) : Group.FG (FundamentalGroup F.Outside a) := by
  let _ := path_connected F
  exact finite_of_core_filling F (compact_core_filling F a) a

end TwoLink.External.Exterior
