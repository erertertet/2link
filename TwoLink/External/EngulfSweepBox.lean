module

public import TwoLink.External.EngulfPlate

/-!
# The unit coordinate box

Describe compactness, interior and frontier in the Euclidean norm.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Function

theorem box_compact (p : ℕ) : IsCompact (box p) := by
  let a : Fin p → ℝ := fun _ => -1
  let b : Fin p → ℝ := fun _ => 1
  have he : box p = WithLp.toLp 2 '' Icc a b := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp,⟨fun i => (abs_le.mp (hx i)).1,fun i => (abs_le.mp (hx i)).2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩ i
      exact abs_le.mpr ⟨hu.1 i,hu.2 i⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp _ _)

variable {p : ℕ} {x : E p}

theorem box_inside : x ∈ interior (box p) ↔ ∀ i, |x i| < 1 := by
  let P (i : Fin p) : E p →L[ℝ] ℝ := EuclideanSpace.proj i
  have hs (i : Fin p) : Surjective (P i) := fun y => ⟨WithLp.toLp 2 (fun _ => y),rfl⟩
  have he : box p = ⋂ i, P i ⁻¹' Icc (-1) 1 :=
    Set.ext fun z => by rw [mem_iInter]; exact forall_congr' fun i => abs_le
  rw [he,interior_iInter_of_finite,mem_iInter]
  refine forall_congr' fun i => ?_
  rw [← ((P i).isOpenMap (hs i)).preimage_interior_eq_interior_preimage
    (P i).continuous,interior_Icc]
  exact abs_lt.symm

theorem box_frontier : x ∈ frontier (box p) ↔ x ∈ box p ∧ ∃ i, |x i| = 1 := by
  rw [frontier,(box_compact p).isClosed.closure_eq,mem_sdiff,box_inside]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h.2
    exact ⟨h.1,i,(h.1 i).eq_of_not_lt hi⟩
  · rintro ⟨hx,i,hi⟩
    exact ⟨hx,fun h => hi.not_lt (h i)⟩

end TwoLink.External.Engulf
