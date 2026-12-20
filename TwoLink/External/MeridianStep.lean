module

public import TwoLink.External.MeridianRing

/-!
# Filling disk centers one at a time

Start with the complement of every center. At a step the old open
subset is enlarged by one open disk. The common portion is the open
punctured disk, with inclusion homotopic to the attaching loop composed
with angular projection.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Metric Topology Function SurgerySpace

variable {B : Type} [TopologicalSpace B] {m : ℕ} (a : Fin m → C(Sphere 1,B))

structure Stage where
  U : Set (Y a)
  isOpen : IsOpen U
  old : (range (center a))ᶜ ⊆ U

namespace Stage

def start : Stage a where
  U := (range (center a))ᶜ
  isOpen := by
    rw [show range (center a) = ⋃ i, {center a i} by ext; simp]
    exact (isClosed_iUnion_of_finite (center_closed a)).isOpen_compl
  old := Subset.rfl

theorem absent (i : Fin m) : center a i ∉ (start a).U :=
  fun h => h (mem_range_self i)

variable {a} (D : Stage a)

abbrev Space := ↥D.U

def punctured : C(Off a,D.Space) := .inclusion D.old

def bottom : C(B,D.Space) := D.punctured.comp (liftBase a)

def add (i : Fin m) : Stage a where
  U := D.U ∪ range (inside a i)
  isOpen := D.isOpen.union (inside_open a i).isOpen_range
  old := D.old.trans subset_union_left

lemma mem_add (i j : Fin m) : center a j ∈ (D.add i).U ↔ center a j ∈ D.U ∨ j = i := by
  change _ ∨ center a j ∈ range (inside a i) ↔ _
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨z,he⟩
    exact (disk_unique a (by simp) (show disk a j 0 = disk a i z.val from he.symm)).1
  · rintro rfl
    exact ⟨⟨0,mem_ball_self zero_lt_one⟩,rfl⟩

def left (i : Fin m) : C(D.Space,(D.add i).Space) := .inclusion subset_union_left

def right (i : Fin m) : C(Interior,(D.add i).Space) :=
  ⟨_,(inside a i).continuous.subtype_mk (fun z => Or.inr (mem_range_self z))⟩

def common (i : Fin m) : C(Ring,D.Space) := D.punctured.comp (traceRing a i)

theorem common_homotopy (i : Fin m) :
    (D.common i).Homotopic ((D.bottom.comp (a i)).comp angle) :=
  (ContinuousMap.Homotopic.refl D.punctured).comp (trace_homotopy a i)

theorem left_open (i : Fin m) : IsOpenEmbedding (D.left i) :=
  IsOpenEmbedding.of_comp _ (D.add i).isOpen.isOpenEmbedding_subtypeVal
    D.isOpen.isOpenEmbedding_subtypeVal

theorem right_open (i : Fin m) : IsOpenEmbedding (D.right i) :=
  IsOpenEmbedding.of_comp _ (D.add i).isOpen.isOpenEmbedding_subtypeVal (inside_open a i)

theorem common_emb (i : Fin m) : IsEmbedding (D.common i) := by
  apply IsEmbedding.of_comp (D.common i).continuous continuous_subtypeVal
  change IsEmbedding (inside a i ∘ inner)
  exact (inside_open a i).isEmbedding.comp inner_emb

theorem full (i : Fin m) (z : (D.add i).Space) :
    z ∈ range (D.left i) ∨ z ∈ range (D.right i) := by
  rcases z.property with h|⟨x,hx⟩
  · exact Or.inl ⟨⟨_,h⟩,rfl⟩
  · exact Or.inr ⟨x,Subtype.ext hx⟩

theorem overlap {i : Fin m} (hi : center a i ∉ D.U) :
    range (D.common i) = D.left i ⁻¹' range (D.right i) := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨inner q,rfl⟩
  · rintro ⟨x,hx⟩
    have he : disk a i x.val = z.val := congrArg Subtype.val hx
    have hn : x.val ≠ 0 := by
      intro h
      rw [h] at he
      apply hi
      change disk a i 0 ∈ D.U
      rw [he]
      exact z.property
    have hr : ‖x.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using x.property
    exact ⟨⟨⟨x.val,hn⟩,hr⟩,Subtype.ext he⟩

theorem common_range {i : Fin m} (hi : center a i ∉ D.U) :
    range ((D.left i).comp (D.common i)) = range (D.left i) ∩ range (D.right i) := by
  change range (D.left i ∘ D.common i) = _
  rw [Set.range_comp,D.overlap hi,image_preimage_eq_inter_range,inter_comm]

theorem common_connected {i : Fin m} (hi : center a i ∉ D.U) :
    IsPathConnected (range (D.left i) ∩ range (D.right i)) := by
  rw [← D.common_range hi]
  have := ring_connected
  exact isPathConnected_range (ContinuousMap.continuous _)

theorem step_connected [PathConnectedSpace D.Space] {i : Fin m} (hi : center a i ∉ D.U) :
    PathConnectedSpace (D.add i).Space := by
  have := interior_contractible
  have h := (isPathConnected_range (D.left i).continuous).union
    (isPathConnected_range (D.right i).continuous) (D.common_connected hi).nonempty
  rw [show range (D.left i) ∪ range (D.right i) = univ from eq_univ_of_forall (D.full i)] at h
  exact pathConnectedSpace_iff_univ.mpr h

inductive Built : Stage a → Prop
  | start : Built (start a)
  | step {D : Stage a} (hD : Built D) {i} (hi : center a i ∉ D.U) : Built (D.add i)

variable (a) in
theorem exists_built (S : Finset (Fin m)) :
    ∃ D : Stage a, D.Built ∧ ∀ i, center a i ∈ D.U ↔ i ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨start a,.start,fun i => iff_of_false (absent a i) (Finset.notMem_empty i)⟩
  | @insert i S hi ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨D.add i,.step hD (fun e => hi ((h i).mp e)),fun j => ?_⟩
    rw [D.mem_add,h,Finset.mem_insert,or_comm]

variable (a) in
theorem whole : ∃ D : Stage a, D.Built ∧ D.U = univ := by
  obtain ⟨D,hD,h⟩ := exists_built a Finset.univ
  refine ⟨D,hD,eq_univ_of_forall fun z => ?_⟩
  by_cases hz : z ∈ range (center a)
  · obtain ⟨i,rfl⟩ := hz
    exact (h i).mpr (Finset.mem_univ _)
  · exact D.old hz

end Stage
end TwoLink.External.MeridianAttach
