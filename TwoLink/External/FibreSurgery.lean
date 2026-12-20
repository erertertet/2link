module

public import TwoLink.External.FibreBody

/-!
# A framed circle surgery on a compact three-dimensional domain

The closure of the solid torus lies in the interior. The original
parametrization of the boundary passes through the common exterior.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open Set Function Filter Topology Manifold SurgerySpace
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold

structure Site (B : FibreBody) where
  t : Tube B.X 1 1
  smooth : t.Smooth 3
  inside : closure (range t.map) ⊆ interior B.K

namespace Site

variable {B : FibreBody} (P : B.Site)

instance atlas : ChartedSpace (E 3) P.t.Result := P.t.atlas rfl

instance manifold : IsManifold (𝓡 3) ∞ P.t.Result := P.t.manifold P.smooth rfl

lemma map_interior (z : Patch 1 1) : P.t.map z ∈ interior B.K :=
  P.inside (subset_closure (mem_range_self z))

lemma mem (z : Patch 1 1) : P.t.map z ∈ B.K := interior_subset (P.map_interior z)

lemma core_interior (x : Sphere 1) : P.t.core x ∈ interior B.K := P.map_interior (x,0)

lemma rim_old (x : Sphere 2) : B.c (x,0) ∈ P.t.old :=
  P.t.frontier_old P.mem (B.rim_frontier x)

lemma smooth_rim (x : Sphere 2) : ∀ᶠ z in 𝓝 (x,(0:ℝ)),
    ContMDiffAt RimModel (𝓡 3) ∞ (P.t.transfer ∘ B.c) z := by
  filter_upwards [B.smooth x,(B.smooth x).self_of_nhds.continuousAt.eventually
    (P.t.old.isOpen.eventually_mem (P.rim_old x))] with z hz hz'
  exact (P.t.transfer_local P.smooth rfl hz').contMDiffAt.comp z hz

lemma side_rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x,
    P.t.transfer (B.c (x,t)) ∈ P.t.region B.K ↔ 0 ≤ t := by
  have hu : univ ×ˢ ({0} : Set ℝ) ⊆ interior (B.c ⁻¹' (P.t.old : Set B.X)) := by
    rintro ⟨x,t⟩ ⟨_,h⟩
    obtain rfl : t = 0 := h
    exact mem_interior_iff_mem_nhds.mpr ((B.smooth x).self_of_nhds.continuousAt
      (P.t.old.isOpen.mem_nhds (P.rim_old x)))
  obtain ⟨U,V,_,ho,hU,hV,h⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior hu
  filter_upwards [B.side,ho.mem_nhds (hV (mem_singleton 0))] with t ht hv x
  have hx : B.c (x,t) ∈ P.t.old :=
    interior_subset (s := B.c ⁻¹' (P.t.old : Set B.X)) (h (show (x,t) ∈ U ×ˢ V from ⟨hU (mem_univ _),hv⟩))
  rw [P.t.transfer_mem P.mem hx,ht]

def result : FibreBody where
  X := P.t.Result
  hausdorff := inferInstance
  countable := inferInstance
  manifold := inferInstance
  K := P.t.region B.K
  compact := P.t.compact P.mem B.compact
  c := P.t.transfer ∘ B.c
  smooth := P.smooth_rim
  boundary := by
    rw [P.t.frontier_eq P.mem,B.boundary,← range_comp]
    rfl
  side := P.side_rim

lemma rim_eq (x : Sphere 2) (t : ℝ) : P.result.c (x,t) = P.t.transfer (B.c (x,t)) := rfl

lemma keep_mem (x : P.t.old) : P.t.keep x ∈ P.result.K ↔ x.val ∈ B.K := by
  change x ∈ P.t.keep ⁻¹' P.t.region B.K ↔ _
  rw [P.t.keep_preimage P.mem]
  rfl

lemma keep_int (x : P.t.old) :
    P.t.keep x ∈ interior P.result.K ↔ x.val ∈ interior B.K := P.t.keep_interior P.mem x

lemma insert_int (z : Patch 1 1) : P.t.insert z ∈ interior P.result.K :=
  P.t.insert_interior z

lemma transfer_int {x : B.X} (hx : x ∈ P.t.old) :
    P.t.transfer x ∈ interior P.result.K ↔ x ∈ interior B.K :=
  P.t.transfer_interior P.mem hx

end Site

end TwoLink.External.FibreBody
