module

public import TwoLink.External.CrossIntersection
public import TwoLink.External.SingularCollarTube
public import TwoLink.External.SingularCutSwap

/-!
# Isotropy of the surgery kernel

Push the relation from the punctured cobordism into its simply
connected open thickening. The entire filling chain avoids the core,
so the intersection calculation applies to the original shell map.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Set Topology Cut Local Product External.Diag

namespace Cross

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]

theorem isotropic [T2Space X] [ChartedSpace Model X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {t : C(S × Cut.E,X)} (ht : IsOpenEmbedding t)
    (i : C(U,X)) (hi : ∀ u, i u ∉ range (core t)) (l : C(S × S,U))
    (hl : ∀ p, i (l p) = t (p.1,p.2.val)) (a b : S) (o : Orientation) :
    Isotropic l a b o := by
  intro m k h
  obtain ⟨B⟩ := Form.exists_form (X := X)
  obtain ⟨z,hz⟩ := represented (o 1)
  have hn : o 1 ≠ 0 := (map_ne_zero_iff o o.injective).mpr one_ne_zero
  have he := (represents_zsmul (hz.push (parallel l b)) m).sub
    (represents_zsmul (hz.push (meridian l a)) k)
  obtain ⟨w,hw⟩ := he.zero_iff.mp h
  have hc : Inside (range (core t))ᶜ (push 3 i w) :=
    (push_inside _ _).mono (range_subset_iff.mpr hi)
  have hp : i.comp (parallel l b) = t.comp (horizontal b.val) :=
    ContinuousMap.ext fun x => hl (x,b)
  have hm : i.comp (meridian l a) = (t.comp (vertical a)).comp unitSphere :=
    ContinuousMap.ext fun x => hl (a,x)
  apply intersection B ht hz hn a b hc
  rw [d_push,hw,map_sub,map_zsmul,map_zsmul,← push_comp,← push_comp,hp,hm,
    push_comp (t.comp (vertical a))]
  rfl

end Cross

namespace Collar

open Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (SphereCharts.Space 4) X] {m : ℕ}
    {V : Cobordism X} {L : Link X m} {F : V.Filling L} {s : F.Embedded}

theorem isotropic (T : Cobordism.Filling.Tube s) (l : C(S × S,s.Punctured))
    (hl : ∀ p, (l p).val.val = T.map (p.1,p.2.val)) (a b : S) (o : Cut.Orientation) :
    Cut.Isotropic l a b o := by
  let : Nonempty X := ⟨V.mark (F.inclusion (s.map (SphereCharts.pole 2)))⟩
  let := V.hausdorff
  let := simplyConnected V
  let := locallyPathConnected V
  let _ := (open_extended V).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let _ := ChartedSpace.comp (SphereCharts.Space 5) V.Y (M V)
  let i : C(s.Punctured,M V) := (ContinuousMap.subtypeVal _).comp (includeDeleted T)
  have hi : ∀ u, i u ∉ range (core (tube T)) := include_mem T
  have he : ∀ p, i (l p) = tube T (p.1,p.2.val) := fun p => Subtype.ext (hl p)
  exact Cross.isotropic (X := M V) (U := s.Punctured) (tube_open T) i hi l he a b o

end Collar
end TwoLink.Singular
