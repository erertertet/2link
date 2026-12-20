module

public import TwoLink.External.SingularCollar
public import TwoLink.External.SingularFinite
public import TwoLink.Ambient.Middle

/-!
# Retracting the two exterior collars

The complement of the compact cobordism in its thickening has a disjoint
open cover by two outer collars. After retraction its homology maps into
the sum of the images of the two ends, also when the target is punctured
along a sphere in the interior.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Collar

open Set Topology Ambient External.GP
open Ambient (H)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}
  {V : Cobordism X} {L : Link X m} {F : V.Filling L} (s : F.Embedded)

theorem avoids_frontier {p : V.Space} (hp : p.val ∈ frontier V.region) :
    p ∉ range (F.inclusion.comp s.map) := by
  rintro ⟨x,rfl⟩
  exact hp.2 (s.inside x)

def inOff : C(X,s.Punctured) :=
  ⟨fun x => ⟨V.incoming.endMap x,avoids_frontier s
    (by rw [V.boundary]; exact Or.inl ⟨x,rfl⟩)⟩,V.incoming.endMap.continuous.subtype_mk _⟩

def outOff : C(X,s.Punctured) :=
  ⟨fun x => ⟨V.outgoing.endMap x,avoids_frontier s
    (by rw [V.boundary]; exact Or.inr ⟨x,rfl⟩)⟩,V.outgoing.endMap.continuous.subtype_mk _⟩

lemma inOff_val (x : X) : (inOff s x).val = V.incoming.endMap x := rfl

lemma outOff_val (x : X) : (outOff s x).val = V.outgoing.endMap x := rfl

variable (V)

abbrev Outer := ↥(range (into V))ᶜ

def val : C(Outer V,V.Y) := (.subtypeVal _ : C(M V,V.Y)).comp (.subtypeVal _)

lemma val_off (x : Outer V) : val V x ∉ V.region := by
  intro h
  exact x.property ⟨⟨x.val.val,h⟩,rfl⟩

abbrev ends : Cover (Outer V) where
  U := val V ⁻¹' range V.incoming.c
  V := val V ⁻¹' range V.outgoing.c
  ou := (collar_open V.incoming).isOpen_range.preimage (val V).continuous
  ov := (collar_open V.outgoing).isOpen_range.preimage (val V).continuous
  cover x := x.val.property.resolve_left (fun h => val_off V x (interior_subset h))

lemma overlap_empty : IsEmpty (ends V).W :=
  ⟨fun z => disjoint_left.mp V.separate z.property.1 z.property.2⟩

variable [Nonempty X]

def base (c : EndCollar X V.region) :
    C(↥(val V ⁻¹' range c.c),X) where
  toFun z := (coords V c (val V z.val)).1
  continuous_toFun := by
    have hc : ContinuousOn (coords V c) (range c.c) :=
      (coords_source V c) ▸ (coords V c).continuousOn
    exact (hc.comp_continuous ((val V).continuous.comp continuous_subtypeVal)
      (fun z => z.property)).fst

variable {V}

def endpoints : C(Outer V,s.Punctured) :=
  ⟨fun z => ⟨retract V z.val,avoids_frontier s (retract_off V z.property)⟩,
    ((retract V).continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma left_end : (endpoints s).comp (.subtypeVal (ends V).U) =
    (inOff s).comp (base V V.incoming) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨a,t⟩,h⟩ := z.property
  have ht : t ≤ 0 := le_of_not_ge (fun e => val_off V z.val (h ▸ (V.incoming.inside a t).mpr e))
  apply Subtype.ext
  change retract V z.val.val = V.incoming.endMap (coords V V.incoming (val V z.val)).1
  rw [← h,coords_apply]
  exact retract_incoming V h.symm ht

lemma right_end : (endpoints s).comp (.subtypeVal (ends V).V) =
    (outOff s).comp (base V V.outgoing) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨a,t⟩,h⟩ := z.property
  have ht : t ≤ 0 := le_of_not_ge (fun e => val_off V z.val (h ▸ (V.outgoing.inside a t).mpr e))
  apply Subtype.ext
  change retract V z.val.val = V.outgoing.endMap (coords V V.outgoing (val V z.val)).1
  rw [← h,coords_apply]
  exact retract_outgoing V h.symm ht

theorem ends_sum {n : ℕ} (x : H (n+1) (Outer V)) :
    ∃ a b, Ambient.push (n+1) (endpoints s) x =
      Ambient.push (n+1) (inOff s) a + Ambient.push (n+1) (outOff s) b := by
  let := overlap_empty V
  let := empty_homology (X := (ends V).W) n
  obtain ⟨a,b,h⟩ := ((ends V).δ_eq_zero x).mp (Subsingleton.elim _ _)
  rw [h,map_add,← Ambient.push_comp,← Ambient.push_comp,left_end,right_end,
    Ambient.push_comp,Ambient.push_comp]
  exact ⟨_,_,rfl⟩

end TwoLink.Singular.Collar
