module

public import TwoLink.External.SurgeryRegion
public import TwoLink.External.SurgeryManifold

/-!
# The common exterior of two dual surgery cores

The transfer map is a diffeomorphism between the two open exteriors.
Its inverse takes the interior of the modified region off the belt
sphere into the old interior.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Tube

open Set Topology Filter Manifold
open scoped Manifold Topology ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X] {n p q : ℕ} (T : Tube X p q)

def belt (x : Sphere q) := T.insert (x,0)

theorem keep_range : range T.keep = (range T.belt)ᶜ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ ⟨b,h⟩
    exact (T.keep_eq_insert.mp h.symm).1 rfl
  · intro hy
    rcases T.cover y with h | ⟨z,rfl⟩
    · exact h
    have hz : z.2 ≠ 0 := fun h => hy ⟨z.1,congrArg T.insert (Prod.ext rfl h.symm)⟩
    exact ⟨⟨_,T.map_mem_old.mpr (flip_nonzero hz)⟩,T.keep_eq_insert.mpr ⟨hz,rfl⟩⟩

def common : OpenPartialHomeomorph X T.Result :=
  T.incl.symm.trans (T.keep_open.toOpenPartialHomeomorph T.keep)

lemma common_source : T.common.source = T.old := by
  rw [common,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    incl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source,preimage_univ,inter_univ]

lemma common_target : T.common.target = range T.keep := by
  rw [common,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    incl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem undo_keep (x : T.old) : T.common.symm (T.keep x) = x.val := by
  rw [← T.transfer_val]
  exact T.common.left_inv (by rw [T.common_source]; exact x.property)

theorem undo_interior {S : Set X} (hs : ∀ z, T.map z ∈ S) :
    MapsTo T.common.symm (interior (T.region S) \ range T.belt) (interior S) := by
  rintro y ⟨hy,h⟩
  obtain ⟨x,rfl⟩ : y ∈ range T.keep := by rw [T.keep_range]; exact h
  rw [T.undo_keep]
  exact (T.keep_interior hs x).mp hy

variable [ChartedSpace (E n) X] [IsManifold (𝓡 n) ∞ X]
    (hf : T.Smooth n) (dim : p + q + 1 = n)

def commonDiff :
    letI := T.atlas dim
    PartialDiffeomorph (𝓡 n) (𝓡 n) X T.Result ∞ := by
  letI := T.atlas dim
  refine ⟨T.common.toPartialEquiv,T.common.open_source,T.common.open_target,?_,?_⟩
  · change ContMDiffOn (𝓡 n) (𝓡 n) ∞ T.transfer T.common.source
    rw [T.common_source]
    intro x hx
    have h : ContMDiffAt (𝓡 n) (𝓡 n) ∞ T.incl.symm x := by
      apply (ContMDiffAt.subtypeVal_comp_iff T.old _ _).mp
      apply (contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := x)).congr_of_eventuallyEq
      filter_upwards [T.old.isOpen.mem_nhds hx] with y hy
      exact T.val_inv hy
    exact ((T.keep_local hf dim _).contMDiffAt.comp x h).contMDiffWithinAt
  · change ContMDiffOn (𝓡 n) (𝓡 n) ∞ T.common.symm T.common.target
    rw [T.common_target]
    rintro _ ⟨x,rfl⟩
    have h := T.keep_local hf dim x
    have hs := h.contMDiffAt_localInverse
    apply ContMDiffAt.contMDiffWithinAt
    apply ((contMDiff_subtypeVal _).comp (T.keep x) hs).congr_of_eventuallyEq
    filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with y hy
    exact (congrArg T.common.symm (h.localInverse_right_inv hy).symm).trans (T.undo_keep _)

include hf in
theorem transfer_local {x : X} (hx : x ∈ T.old) :
    letI := T.atlas dim
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ T.transfer x := by
  let _ := T.atlas dim
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ (T.commonDiff hf dim)
    (show x ∈ T.common.source by rwa [T.common_source])

include hf in
theorem undo_local {y : T.Result} (hy : y ∉ range T.belt) :
    letI := T.atlas dim
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ T.common.symm y := by
  let _ := T.atlas dim
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ (T.commonDiff hf dim).symm
    (show y ∈ T.common.target by rw [T.common_target,T.keep_range]; exact hy)

end TwoLink.External.SurgerySpace.Tube
