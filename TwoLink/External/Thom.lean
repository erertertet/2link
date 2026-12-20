module

public import TwoLink.External.ThomBoundary
public import TwoLink.External.SphereHomology
public import TwoLink.External.Complement

/-!
# Surjectivity from the actual ball exterior

For a collared filling with incoming sphere link, assume its fundamental
group marking is injective after abelianization. Every integral class
of degree two in the cobordism lifts to the complement of the disks.
No Thom isomorphism or meridian choice is required.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Set Topology Metric Ambient

variable {m : ℕ} {L : TwoLink m} {V : Cobordism (Sphere 4)}
    {P : Type} [Group P]

private theorem inj_of_comp {G H : Type} [Group G] [Group H] (f : G →* H)
    (g : H →* P) (h : Function.Injective (Group.Abelianization.map (g.comp f))) :
    Function.Injective (Group.Abelianization.map f) := by
  rw [← Group.Abelianization.map_comp] at h
  exact fun _ _ e => h (congrArg (Group.Abelianization.map g) e)

theorem surjective (hm : 2 ≤ m) (F : V.Filling (fromSphere L))
    [PathConnectedSpace F.Outside] {x : L.Complement} {φ : L.LinkGroup x →* P}
    (h : F.Marked φ) (hi : Function.Injective (Group.Abelianization.map φ)) :
    Function.Surjective (Ambient.push 2 F.inclusion) := by
  obtain ⟨T⟩ := hasProductTube hm L
  have : PathConnectedSpace (fromSphere L).Exterior := T.connected hm
  obtain ⟨e,he⟩ := h
  have ha : Function.Injective (Group.Abelianization.map (FundamentalGroup.map F.bottom x)) := by
    rw [← he] at hi
    exact inj_of_comp _ e.toMonoidHom hi
  have hk : IsOpenEmbedding F.inclusion := by
    refine ⟨IsEmbedding.subtypeVal,?_⟩
    rw [range_inclusion]
    exact (GP.clear_open F).preimage continuous_subtypeVal
  apply criterion (incoming_embedding V) hk (bottom_embedding F) (incoming_overlap F)
    ha (sphere_h₂_zero (by decide)) (flat_all T F)
  intro p hp
  rw [range_inclusion,mem_preimage] at hp
  have hm : p.val ∈ ⋃ i, F.disk i '' closedBall (0 : E 3) 1 := not_not.mp hp
  obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hm
  let B := closedBall (0 : E 3) 1
  have hb : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  obtain ⟨z⟩ := (NormedSpace.sphere_nonempty (x := (0 : E 3)) (r := 1)).mpr zero_le_one |>.coe_sort
  exact ⟨↥B,inferInstance,hb,disk F i,⟨⟨u,hu⟩,Subtype.ext he⟩,disk_not_outside F i,
    ⟨z.val,sphere_subset_closedBall z.property⟩,(boundary_chart T F i z).2⟩

end TwoLink.External.Thom
