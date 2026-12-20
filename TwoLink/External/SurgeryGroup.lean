module

public import TwoLink.External.SurgeryChart
public import TwoLink.External.SurgeryPaths

/-!
# Fundamental groups of punctured product neighborhoods

A tube minus its core has the form Sᵖ × Sᑫ × (0,∞). For p,q ≥ 2 the
inclusion of the core exterior induces an isomorphism of fundamental
groups. In particular the two puncture calculations preserve the
marking in a five-dimensional surgery on a two-sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Topology Function

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {p q : ℕ}

lemma simple_range {f : A → X} [SimplyConnectedSpace A] (hf : IsEmbedding f) :
    IsSimplyConnected (range f) :=
  hf.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

lemma sphere_connected (h : 1 ≤ p) : PathConnectedSpace (Sphere p) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (E := E (p+1)) (by
      rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
      norm_cast
      omega) 0 (r := 1) zero_le_one)

abbrev Deleted (q : ℕ) := ↥({0}ᶜ : Set (E (q+1)))

lemma deleted_connected (h : 1 ≤ q) : PathConnectedSpace (Deleted q) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
      norm_cast
      omega) _)

lemma deleted_simple (h : 2 ≤ q) : SimplyConnectedSpace (Deleted q) := by
  have := simplyConnected_sphere h
  have : ContractibleSpace ↥(Ioi (0:ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  have : SimplyConnectedSpace (Sphere q × ↥(Ioi (0:ℝ))) := ProductTube.simplyConnected_prod
  exact (homeomorphUnitSphereProd (E (q+1))).toHomotopyEquiv.simplyConnectedSpace

namespace Tube

variable (T : Tube X p q) {i : C(A,X)}

def overlap (z : Sphere p × Deleted q) := T.map (z.1,z.2.val)

theorem overlap_open : IsOpenEmbedding T.overlap :=
  T.emb.comp (IsOpenEmbedding.id.prodMap isOpen_compl_singleton.isOpenEmbedding_subtypeVal)

theorem map_simple (hp : 2 ≤ p) : IsSimplyConnected (range T.map) := by
  have := simplyConnected_sphere hp
  have : SimplyConnectedSpace (Patch p q) := ProductTube.simplyConnected_prod
  exact simple_range T.emb.isEmbedding

variable (he : range i = (range T.core)ᶜ)
include he

lemma full (x : X) : x ∈ range i ∨ x ∈ range T.map := by
  rw [he]
  exact or_iff_not_imp_left.mpr fun h => by
    obtain ⟨a,rfl⟩ := not_not.mp h
    exact ⟨(a,0),rfl⟩

theorem inter : range i ∩ range T.map = range T.overlap := by
  rw [he]
  ext x
  constructor
  · rintro ⟨hx,z,rfl⟩
    have hn : z.2 ≠ 0 := fun h => hx (T.map_core_iff.mpr h)
    exact ⟨(z.1,⟨z.2,hn⟩),rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨fun h => z.2.property (T.map_core_iff.mp h),⟨(z.1,z.2.val),rfl⟩⟩

theorem inter_connected (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsPathConnected (range i ∩ range T.map) := by
  rw [T.inter he]
  have := sphere_connected hp
  have := deleted_connected hq
  exact isPathConnected_range T.overlap_open.continuous

theorem inter_simple (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsSimplyConnected (range i ∩ range T.map) := by
  rw [T.inter he]
  have := simplyConnected_sphere hp
  have := deleted_simple hq
  have : SimplyConnectedSpace (Sphere p × Deleted q) := ProductTube.simplyConnected_prod
  exact simple_range T.overlap_open.isEmbedding

variable (hi : IsOpenEmbedding i)
include hi

theorem exterior_connected [PathConnectedSpace X] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    PathConnectedSpace A :=
  PathCover.connected hi T.emb.isOpen_range (T.full he) (T.inter_connected he hp hq)

theorem exterior_group [PathConnectedSpace A] (hp : 2 ≤ p) (hq : 2 ≤ q) (a : A) :
    Bijective (FundamentalGroup.map i a) :=
  PathCover.bijective hi T.emb.isOpen_range (T.full he) (T.inter_simple he hp hq)
    (T.map_simple hp) a

theorem exterior_simple [SimplyConnectedSpace X] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    SimplyConnectedSpace A := by
  have := T.exterior_connected he hi (by omega) (by omega)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,fun a u => Path.Homotopic.Quotient.eq.mp ?_⟩
  exact congrArg FundamentalGroup.toPath
    ((T.exterior_group he hi hp hq a).1
      (a₁ := FundamentalGroup.fromPath ⟦u⟧)
      (a₂ := FundamentalGroup.fromPath ⟦Path.refl a⟧) (Subsingleton.elim _ _))

omit hi in
theorem fill_connected [PathConnectedSpace A] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    PathConnectedSpace X := by
  have := sphere_connected hp
  have h := (isPathConnected_range i.continuous).union
    (isPathConnected_range T.emb.continuous) (T.inter_connected he hp hq).nonempty
  rw [show range i ∪ range T.map = univ from eq_univ_of_forall (fun x => T.full he x)] at h
  exact pathConnectedSpace_iff_univ.mpr h

theorem fill_simple [SimplyConnectedSpace A] (hp : 2 ≤ p) (hq : 1 ≤ q) :
    SimplyConnectedSpace X :=
  simplyConnected_of_two_sets hi.isOpen_range T.emb.isOpen_range (simple_range hi.isEmbedding)
    (T.map_simple hp) (T.inter_connected he (by omega) hq)
    (eq_univ_of_forall (fun x => T.full he x))

end Tube
end TwoLink.External.SurgerySpace
