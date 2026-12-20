module

public import TwoLink.External.LocalCentral
public import TwoLink.External.LocalDescent
public import TwoLink.External.SphereCochain

/-!
# Integral second homology of the link group

Each punctured tube has infinite cyclic fundamental group, as seen by
the angular projection and its section. Obstructions to lifting a central
extension restrict to zero there. Extending by zero across the cores and
using the two charts on the ambient sphere makes each obstruction exact.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Topology LocalCochain TwoLink.Algebra

namespace ProductTube

open FundamentalGroup
open Path.Homotopic.Quotient renaming mk → pathClass

/-- Fixing the position on the core and the radius gives a right inverse to
the angular projection. Thus the known cyclic group is infinite. -/
def angular (x : Overlap) : FundamentalGroup Overlap x ≃* Multiplicative ℤ := by
  let r : C(Overlap, AddCircle (1:ℝ)) := ⟨fun p => p.2.2,continuous_snd.snd⟩
  let j : C(AddCircle (1:ℝ), Overlap) := ⟨fun t => (x.1,x.2.1,t),
    continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩
  have hs : Function.Surjective (FundamentalGroup.map r x) := by
    intro g
    obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    refine ⟨fromPath (pathClass (q.map j.continuous)),?_⟩
    exact congrArg fromPath hq
  let e := AddCircle.windingNumberIso (r x)
  have : Infinite (FundamentalGroup Overlap x) :=
    Infinite.of_surjective _ (e.surjective.comp hs)
  have := cyclic_overlap x
  exact mulEquivOfCyclicCardEq (by rw [Nat.card_eq_zero_of_infinite,Nat.card_eq_zero_of_infinite])

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

def tubes : Set (Sphere 4) := ⋃ i, range (T.tubeMap i)

theorem open_tubes : IsOpen T.tubes :=
  isOpen_iUnion (fun i => (T.tubeOpen i).isOpen_range)

theorem cover (x : Sphere 4) : x ∈ L.carrierᶜ ∨ x ∈ T.tubes :=
  (T.tubeCover x).imp_right mem_iUnion.mpr

def overlap (i : Fin m) : Overlap → Sphere 4 := T.tubeMap i ∘ punctured

theorem overlap_open (i : Fin m) : IsOpenEmbedding (T.overlap i) :=
  (T.tubeOpen i).comp open_punctured

theorem overlap_disjoint : Pairwise (fun i j => Disjoint (range (T.overlap i))
    (range (T.overlap j))) :=
  fun _ _ h => (T.tubeDisjoint h).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)

theorem overlapMap_open (i : Fin m) : IsOpenEmbedding (T.overlapMap i) :=
  ((isOpen_complement L).isOpenEmbedding_subtypeVal.of_comp_iff _).mp (T.overlap_open i)

theorem overlapMap_disjoint : Pairwise (fun i j => Disjoint (range (T.overlapMap i))
    (range (T.overlapMap j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  exact disjoint_left.mp (T.overlap_disjoint hij) ⟨p,rfl⟩ ⟨q,congrArg Subtype.val hq⟩

theorem overlap_cover (x : L.Complement) (hx : x.val ∈ T.tubes) :
    ∃ i, x ∈ range (T.overlapMap i) := by
  obtain ⟨i,b,hb⟩ := mem_iUnion.mp hx
  obtain ⟨d,rfl⟩ := (T.tubeRange i b).mp ⟨x,hb.symm⟩
  exact ⟨i,d,Subtype.ext hb⟩

@[instance_reducible] def overlapCharts (i : Fin m) : ChartedSpace (E 4) Overlap :=
  let V : TopologicalSpace.Opens (Sphere 4) := ⟨_,(T.overlap_open i).isOpen_range⟩
  let : ChartedSpace (E 4) (range (T.overlap i)) := inferInstanceAs (ChartedSpace (E 4) V)
  (T.overlap_open i).isEmbedding.toHomeomorph.symm.chartedSpace

include T in
theorem group_h₂ (hm : 2 ≤ m) (x : L.Complement) : H2Zero (L.LinkGroup x) := by
  let V : TopologicalSpace.Opens (Sphere 4) := ⟨L.carrierᶜ,isOpen_complement L⟩
  let : ChartedSpace (E 4) L.Complement := inferInstanceAs (ChartedSpace (E 4) V)
  let : ChartedSpace (E 4) Overlap := T.overlapCharts ⟨0,by omega⟩
  have : LocallyPathConnectedSpace L.Complement :=
    ChartedSpace.locallyPathConnectedSpace (E 4) L.Complement
  have : LocallyPathConnectedSpace Overlap := ChartedSpace.locallyPathConnectedSpace (E 4) Overlap
  have := T.connected hm
  have := pathConnected_overlap
  obtain ⟨y⟩ := (inferInstance : Nonempty Overlap)
  apply h₂_zero_of_restriction x y T.overlapMap (angular y)
    (chart_neighborhood (d := 4)) (chart_neighborhood (d := 4))
  intro A _ a ha he
  exact exact_on_open sphere_four (isOpen_complement L) T.open_tubes T.cover
    (fun i => T.overlapMap i) T.overlapMap_open T.overlapMap_disjoint T.overlap_cover a ha he

end ProductTube
end TwoLink.External
