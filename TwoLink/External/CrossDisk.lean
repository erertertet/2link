module

public import TwoLink.External.CrossPair
public import TwoLink.External.SingularLocalTube

/-!
# The product of a two-sphere with a three-disk

Its boundary is nonzero in the fourth homology of the punctured tube.
Consequently the product is nonzero relative to the complement of the
core. A fundamental chain of the tube over the core generates at each
point, so the same nonvanishing holds relative to each core point.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set Topology Cut Local
open Ambient (H)

abbrev TubeSpace := S × Cut.E

def central : Set TubeSpace := range (core (ContinuousMap.id TubeSpace))

theorem central_at {z : Chain 5 TubeSpace} (hz : z ∈ Cyc 5 central)
    (h : z ∉ Bdy 5 central) (a : S) : z ∉ Bdy 5 {(a,0)} := by
  have : SimplyConnectedSpace S := External.simplyConnected_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace TubeSpace :=
    (product_inclusion S (0 : Cut.E)).symm.simplyConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (SphereCharts.Space 2) S
  have : LocallyPathConnectedSpace TubeSpace := inferInstance
  have hm : Modeled 5 (univ : Set TubeSpace) :=
    (modeled_charted 2).prod (modeled_charted 3)
  have hk : IsCompact central := isCompact_range (core (ContinuousMap.id TubeSpace)).continuous
  obtain ⟨w,hw,hw'⟩ := fundamental hm hk
  obtain ⟨b,hb⟩ := tube_generator (t := ContinuousMap.id TubeSpace) IsOpenEmbedding.id
  have ha : (a,(0 : Cut.E)) ∈ central := ⟨a,rfl⟩
  have hg := hw' (a,0) ha
  obtain ⟨k,hk⟩ := (hb.of_point hw ha hg).spans _ hz
  intro e
  have e' := (Bdy 5 {(a,(0:Cut.E))}).sub_mem e (bdy_mono (singleton_subset_iff.mpr ha) hk)
  rw [sub_sub_cancel] at e'
  rw [hg.free k e',zero_smul,sub_zero] at hk
  exact h hk

def cylinder : ContinuousMap.HomotopyEquiv (S × S) ↥centralᶜ :=
  let he : IsEmbedding punctured := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hr : range punctured = centralᶜ := tube_kernel (t := ContinuousMap.id TubeSpace)
    IsOpenEmbedding.id
  let e := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  ((ContinuousMap.HomotopyEquiv.refl S).prodCongr radial).trans e.toHomotopyEquiv

lemma cylinder_apply (t : S × S) : (cylinder.toFun t).val = rim t := by
  change (t.1,(radial.toFun t.2).val) = (t.1,t.2.val)
  rw [radial_apply]

abbrev unitSphere : C(S,Cut.E) := .subtypeVal _

variable {z : Chain 2 S} {D : Chain 3 Cut.E}

lemma disk_boundary (hz : d 1 z = 0) (hD : d 2 D = push 2 unitSphere z) :
    d 4 (s23.mul z D) = push 4 (.subtypeVal centralᶜ)
      (push 4 cylinder.toFun (s22.mul z z)) := by
  have eq : (ContinuousMap.subtypeVal _).comp cylinder.toFun = rim :=
    ContinuousMap.ext cylinder_apply
  rw [d_s23,hz,Op.zero_left,zero_add,hD,Op.natural_right,← push_comp,eq]
  rfl

lemma disk_cycle (hz : d 1 z = 0) (hD : d 2 D = push 2 unitSphere z) :
    s23.mul z D ∈ Cyc 5 central := by
  apply External.Diag.mem_relative.mpr
  rw [disk_boundary hz hD]
  exact Inside.included _

theorem disk_nonzero {x : H 2 S} (hz : Represents z x) (hx : x ≠ 0)
    (hD : d 2 D = push 2 unitSphere z) (a : S) :
    s23.mul z D ∉ Bdy 5 {(a,0)} := by
  have ht : d 3 (s22.mul z z) = 0 := by rw [d_s22,hz.cycle,Op.zero_left,map_zero,zero_add]
  let v : Cycles 3 (S × S) := ⟨_,ht⟩
  let w : Cyc 5 central := ⟨_,disk_cycle hz.cycle hD⟩
  apply central_at w.property _ a
  intro h
  have he := δ_eq w _ (disk_boundary hz.cycle hD).symm
    ((represents_class v).push cylinder.toFun)
  rw [δ_bdy w h] at he
  have h0 : classOf 3 v = 0 := (induced 4 cylinder).injective
    (he.symm.trans (map_zero _).symm)
  exact sphere_nonzero (sphereTop 1) hx hz hz hx (h0 ▸ represents_class v)

end TwoLink.Singular.Cross
