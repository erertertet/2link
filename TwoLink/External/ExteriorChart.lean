module

public import TwoLink.External.ExteriorCore
public import TwoLink.External.ExteriorSphere

/-!
# Compact core for the exterior of a disk filling

The same local product charts used for the Thom calculation control
the retraction of loops into a compact set, also at the incoming end.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open Function Set Filter Metric Topology Ambient
open scoped Topology

theorem chart_push {Y M : Type} [TopologicalSpace Y] [NormedAddCommGroup M]
    [NormedSpace ℝ M] {R O : Set Y} [T2Space ↥R] [CompactSpace ↥R]
    {x : R} (B : Thom.Model R O x M) (hx : x ∉ (Subtype.val : R → Y) ⁻¹' O)
    (a : ↥((Subtype.val : R → Y) ⁻¹' O)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Push ((Subtype.val : R → Y) ⁻¹' O) a U := by
  obtain ⟨r,hr,_⟩ := B.choose_radius isOpen_univ (mem_univ _)
  let D := B.box hr
  have h := B.box_center hr
  let C : Chart ((Subtype.val : R → Y) ⁻¹' O) M :=
    ⟨ball B.a r ∩ B.S,r,hr.1,D.map,D.embedding,⟨h.choose⟩,D.outside⟩
  exact C.exists_push hx h a

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X}

abbrev outside (F : V.Filling L) : Set V.Space :=
  {p | ∀ i, ∀ u ∈ closedBall (0 : E 3) 1, F.disk i u ≠ p.val}

lemma outside_eq (F : V.Filling L) :
    outside F = (Subtype.val : V.Space → V.Y) ⁻¹' GP.clear F := by
  ext y
  rw [mem_preimage,GP.outside_iff]
  rfl

lemma outside_open (F : V.Filling L) : IsOpen (outside F) := by
  rw [outside_eq]
  exact (GP.clear_open F).preimage continuous_subtypeVal

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

theorem compact_core_filling (F : V.Filling L) (a : F.Outside) : HasCompactCore F.Outside := by
  let _ : CompactSpace V.Space := isCompact_iff_compactSpace.mp V.compact
  change HasCompactCore ↥(outside F)
  have hn : (outside F).Nonempty := ⟨a.val,a.property⟩
  rw [outside_eq] at hn ⊢
  obtain ⟨y,hy⟩ := hn
  refine compact_core ((GP.clear_open F).preimage continuous_subtypeVal) ⟨y,hy⟩ ?_
  intro p hp
  have hm : p.val ∈ ⋃ i, F.disk i '' closedBall (0 : E 3) 1 := not_not.mp hp
  obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hm
  obtain rfl : Thom.point F i u hu = p := Subtype.ext he
  rcases (mem_closedBall.mp hu).lt_or_eq with h | h
  · obtain ⟨B⟩ := Thom.interior_model (i := i) F (mem_ball.mpr h)
    exact chart_push B hp _
  · obtain ⟨B⟩ := boundary_model F i ⟨u,mem_sphere.mpr h⟩
    exact chart_push B hp _

theorem compact_core_of_tube {L : TwoLink m} {V : Cobordism (Sphere 4)}
    (_T : ProductTube L) (F : V.Filling (fromSphere L)) (a : F.Outside) :
    HasCompactCore F.Outside := compact_core_filling F a

end TwoLink.External.Exterior
