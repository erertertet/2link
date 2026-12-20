module

public import TwoLink.External.SingularCollarBoundary
public import TwoLink.External.SingularLocalTube

/-!
# The class of the surgery shell is carried by the ends

A fundamental chain for the compact region in its open thickening
restricts to a generator on the core of a tube. Its boundary lies
outside the region. Under retraction the boundary therefore lands
on the ends. Naturality with respect to support and the tube calculation
now give the desired relation in the punctured cobordism.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Collar

open Set Topology Ambient Manifold
open Ambient (H)
open Cut (S)
open Local (Cyc Generator)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}
  {V : Cobordism X} {L : Link X m} {F : V.Filling L}
  {s : F.Embedded} (T : Cobordism.Filling.Tube s)

def tube : C(S × E 3,M V) :=
  ⟨fun z => ⟨T.map z,Or.inl (T.inside z)⟩,T.smooth.contMDiff.continuous.subtype_mk _⟩

theorem tube_open : IsOpenEmbedding (tube T) := by
  apply ((open_extended V).isOpenEmbedding_subtypeVal.of_comp_iff _).mp
  let _ : ChartedSpace (E 2 × E 3) (S × E 3) :=
    inferInstanceAs (ChartedSpace (ModelProd (E 2) (E 3)) (S × E 3))
  have h := T.smooth
  rw [← modelWithCornersSelf_prod] at h
  refine External.OpenImmersion.isOpen (A := E 2 × E 3) (B := E 5) h ?_
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]

lemma tube_core (x : S) :
    Cut.core (tube T) x = into V (F.inclusion (s.map x)) := Subtype.ext (T.core x)

lemma core_body : range (Cut.core (tube T)) ⊆ range (into V) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(tube_core T x).symm⟩

abbrev Deleted := ↥(range (Cut.core (tube T)))ᶜ

lemma include_mem (p : s.Punctured) :
    into V p.val ∉ range (Cut.core (tube T)) := by
  rintro ⟨x,h⟩
  rw [tube_core] at h
  exact p.property ⟨x,Subtype.ext (congrArg (fun q : M V => q.val) h)⟩

def includeDeleted : C(s.Punctured,Deleted T) :=
  ⟨fun p => ⟨into V p.val,include_mem T p⟩,
    ((into V).continuous.comp continuous_subtypeVal).subtype_mk _⟩

variable [Nonempty X]

lemma retract_mem (p : Deleted T) :
    retract V p.val ∉ range (F.inclusion.comp s.map) := by
  by_cases h : p.val ∈ range (into V)
  · obtain ⟨y,hy⟩ := h
    rw [← hy,retract_into]
    rintro ⟨x,rfl⟩
    exact p.property ⟨x,(tube_core T x).trans hy⟩
  exact avoids_frontier s (retract_off V h)

def retractDeleted : C(Deleted T,s.Punctured) :=
  ⟨fun p => ⟨retract V p.val,retract_mem T p⟩,
    ((retract V).continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma retract_include :
    (retractDeleted T).comp (includeDeleted T) = ContinuousMap.id s.Punctured :=
  ContinuousMap.ext fun p => Subtype.ext (retract_into V p.val)

lemma retract_end : (retractDeleted T).comp
    (.inclusion (compl_subset_compl.mpr (core_body T))) = endpoints s := rfl

theorem fundamental_chain (V : Cobordism X) :
    ∃ z : Cyc 5 (range (into V)), ∀ x ∈ range (into V), Generator {x} z.val := by
  let := V.hausdorff
  let := simplyConnected V
  let := locallyPathConnected V
  let _ := (open_extended V).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let _ := ChartedSpace.comp (E 5) V.Y (M V)
  obtain ⟨z,hz,gen⟩ := Local.fundamental (n:=3) (Local.modeled_charted 5) (into_compact V)
  exact ⟨⟨z,hz⟩,gen⟩

/-- This version keeps the fundamental chain explicit. -/
theorem shell_boundary (l : C(S × S,s.Punctured))
    (hl : ∀ p, (l p).val.val = T.map (p.1,p.2.val))
    (z : Cyc 5 (range (into V))) (hz : ∀ x ∈ range (into V), Generator {x} z.val)
    (y : H 4 (S × S)) :
    ∃ k : ℤ, Ambient.push 4 l y = k • Ambient.push 4 (endpoints s) (Local.δ 4 _ z) := by
  let := V.hausdorff
  let w : Cyc 5 (range (Cut.core (tube T))) :=
    ⟨z.val,Local.cyc_mono (core_body T) z.property⟩
  have hx := mem_range_self (f := Cut.core (tube T)) (SphereCharts.pole 2)
  obtain ⟨k,hk⟩ := Local.tube_multiple (tube_open T) w hx
    (hz _ (core_body T hx)) ((includeDeleted T).comp l)
    (fun p => Subtype.ext (hl p)) y
  have he := congrArg (Ambient.push 4 (retractDeleted T)) hk
  rw [Ambient.push_comp,← Ambient.push_comp,retract_include,Ambient.push_id,map_zsmul,
    Local.δ_mono (core_body T) z,← Ambient.push_comp,retract_end] at he
  exact ⟨k,he⟩

omit [Nonempty X] in
/-- The entire image of the shell in degree four belongs to the sum of
the two end images. No orientation convention for either end is required. -/
theorem shell_ends (l : C(S × S,s.Punctured))
    (hl : ∀ p, (l p).val.val = T.map (p.1,p.2.val)) (y : H 4 (S × S)) :
    ∃ a b, Ambient.push 4 l y = Ambient.push 4 (inOff s) a + Ambient.push 4 (outOff s) b := by
  let : Nonempty X := ⟨V.mark (F.inclusion (s.map (SphereCharts.pole 2)))⟩
  obtain ⟨z,hz⟩ := fundamental_chain V
  obtain ⟨k,hk⟩ := shell_boundary T l hl z hz y
  rw [hk,← map_zsmul]
  exact ends_sum s _

end TwoLink.Singular.Collar
