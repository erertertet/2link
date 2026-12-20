module

public import TwoLink.External.SurgeryChart

/-!
# Compact regions and their boundary under surgery

A region containing the old tube acquires the entire dual tube.
The interior and frontier have the same pullbacks on the common
open piece. Compactness follows by retaining the complement of a
smaller open cylinder and adding one compact cylinder.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Tube

open Set Topology TopologicalSpace Filter Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] [T2Space X] {p q : ℕ} (T : Tube X p q)

/-- The transfer map is used only off the old core. -/
def transfer : X → T.Result := T.keep ∘ T.incl.symm

lemma val_inv {x : X} (hx : x ∈ T.old) : (T.incl.symm x).val = x := by
  apply T.incl.right_inv
  rwa [incl,Opens.openPartialHomeomorphSubtypeCoe_target]

@[simp] lemma transfer_val (x : T.old) : T.transfer x.val = T.keep x :=
  congrArg T.keep (Subtype.ext (T.val_inv x.property))

lemma transfer_eq {x : X} (hx : x ∈ T.old) : T.transfer x = T.keep ⟨x,hx⟩ :=
  T.transfer_val ⟨x,hx⟩

theorem transfer_inj : InjOn T.transfer T.old := by
  intro x hx y hy h
  rw [T.transfer_eq hx,T.transfer_eq hy] at h
  exact congrArg Subtype.val (T.keep_open.injective h)

theorem transfer_continuous {x : X} (hx : x ∈ T.old) : ContinuousAt T.transfer x := by
  apply T.keep_open.continuous.continuousAt.comp
  apply T.incl.symm.continuousAt
  rwa [OpenPartialHomeomorph.symm_source,incl,Opens.openPartialHomeomorphSubtypeCoe_target]

lemma transfer_map {z : Patch p q} (h : z.2 ≠ 0) :
    T.transfer (T.map z) = T.insert (flip z) :=
  (T.transfer_eq (T.map_mem_old.mpr h)).trans (T.keep_map _ _)

def region (S : Set X) : Set T.Result :=
  T.keep '' (Subtype.val ⁻¹' S) ∪ range T.insert

variable {S : Set X}

lemma insert_interior (z : Patch q p) : T.insert z ∈ interior (T.region S) :=
  interior_maximal (subset_union_right (s := T.keep '' (Subtype.val ⁻¹' S)))
    T.insert_open.isOpen_range (mem_range_self _)

variable (hs : ∀ z, T.map z ∈ S)
include hs

lemma keep_preimage : T.keep ⁻¹' T.region S = Subtype.val ⁻¹' S := by
  ext x
  constructor
  · rintro (⟨y,hy,h⟩ | ⟨z,hz⟩)
    · rwa [← T.keep_open.injective h]
    · change x.val ∈ S
      rw [((T.keep_eq_insert).mp hz.symm).2]
      exact hs _
  exact fun h => .inl ⟨x,h,rfl⟩

theorem keep_interior (x : T.old) :
    T.keep x ∈ interior (T.region S) ↔ x.val ∈ interior S := by
  change x ∈ T.keep ⁻¹' interior (T.region S) ↔ x ∈ Subtype.val ⁻¹' interior S
  rw [T.keep_open.isOpenMap.preimage_interior_eq_interior_preimage T.keep_open.continuous,
    T.keep_preimage hs]
  exact Iff.of_eq (congrArg (fun U => x ∈ U)
    (T.old.isOpen.isOpenMap_subtypeVal.preimage_interior_eq_interior_preimage
      continuous_subtypeVal S).symm)

theorem keep_frontier (x : T.old) :
    T.keep x ∈ frontier (T.region S) ↔ x.val ∈ frontier S := by
  change x ∈ T.keep ⁻¹' frontier (T.region S) ↔ x ∈ Subtype.val ⁻¹' frontier S
  rw [T.keep_open.isOpenMap.preimage_frontier_eq_frontier_preimage T.keep_open.continuous,
    T.keep_preimage hs]
  exact Iff.of_eq (congrArg (fun U => x ∈ U)
    (T.old.isOpen.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage
      continuous_subtypeVal S).symm)

theorem transfer_mem {x : X} (hx : x ∈ T.old) :
    T.transfer x ∈ T.region S ↔ x ∈ S := by
  rw [T.transfer_eq hx]
  exact Iff.of_eq (congrArg (fun s => (⟨x,hx⟩ : T.old) ∈ s) (T.keep_preimage hs))

theorem transfer_interior {x : X} (hx : x ∈ T.old) :
    T.transfer x ∈ interior (T.region S) ↔ x ∈ interior S := by
  rw [T.transfer_eq hx,T.keep_interior hs]

omit [T2Space X] in
theorem map_interior (z : Patch p q) : T.map z ∈ interior S :=
  interior_maximal (range_subset_iff.mpr hs) T.emb.isOpen_range (mem_range_self z)

theorem frontier_old : frontier S ⊆ T.old := by
  rintro x hx ⟨a,rfl⟩
  exact hx.2 (T.map_interior hs (a,0))

theorem frontier_eq : frontier (T.region S) = T.transfer '' frontier S := by
  ext z
  constructor
  · intro hz
    rcases T.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨x.val,(T.keep_frontier hs x).mp hz,T.transfer_val x⟩
    · exact (hz.2 (T.insert_interior y)).elim
  · rintro ⟨x,hx,rfl⟩
    rw [T.transfer_eq (T.frontier_old hs hx),T.keep_frontier hs]
    exact hx

def inner : Set X := T.map '' (univ ×ˢ ball 0 1)

omit hs [T2Space X] in
lemma inner_open : IsOpen T.inner := T.emb.isOpenMap _ (isOpen_univ.prod isOpen_ball)

omit hs in
lemma outer_old {x : X} (hx : x ∉ T.inner) : x ∈ T.old := by
  rintro ⟨a,rfl⟩
  exact hx ⟨(a,0),⟨mem_univ _,mem_ball_self one_pos⟩,rfl⟩

theorem region_eq : T.region S =
    T.transfer '' (S \ T.inner) ∪ T.insert '' (univ ×ˢ closedBall 0 1) := by
  have small {z : Patch q p} (hz : ‖z.2‖ ≤ 1) :
      T.insert z ∈ T.insert '' (univ ×ˢ closedBall 0 1) :=
    ⟨z,⟨mem_univ _,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz)⟩,rfl⟩
  ext w
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨z,rfl⟩)
    · by_cases h : x.val ∈ T.inner
      · obtain ⟨z,⟨_,hz⟩,he⟩ := h
        have hv : z.2 ≠ 0 := T.map_mem_old.mp (he.symm ▸ x.property)
        rw [← T.transfer_val,← he,T.transfer_map hv]
        apply Or.inr
        apply small
        rw [norm_flip,← dist_zero_right]
        exact (mem_ball.mp hz).le
      · exact .inl ⟨x.val,⟨hx,h⟩,T.transfer_val _⟩
    · by_cases hz : ‖z.2‖ ≤ 1
      · exact .inr (small hz)
      have h := (one_pos.trans (lt_of_not_ge hz))
      have hn := norm_pos_iff.mp h
      refine Or.inl ⟨T.map (flip z),⟨hs _,?_⟩,?_⟩
      · rintro ⟨y,⟨_,hy⟩,he⟩
        rw [T.emb.injective he] at hy
        apply hz
        rw [← norm_flip z,← dist_zero_right]
        exact (mem_ball.mp hy).le
      · rw [T.transfer_map (flip_nonzero hn),flip_flip hn]
  · rintro (⟨x,⟨hx,hk⟩,rfl⟩|⟨z,_,rfl⟩)
    · exact (T.transfer_mem hs (T.outer_old hk)).mpr hx
    · exact .inr ⟨z,rfl⟩

theorem compact (hc : IsCompact S) : IsCompact (T.region S) := by
  rw [T.region_eq hs]
  exact ((hc.diff T.inner_open).image_of_continuousOn
    (fun _ h => (T.transfer_continuous (T.outer_old h.2)).continuousWithinAt)).union
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image T.insert_open.continuous)

end TwoLink.External.SurgerySpace.Tube
