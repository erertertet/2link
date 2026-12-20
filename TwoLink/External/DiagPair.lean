module

public import TwoLink.External.DiagRelative
public import TwoLink.External.SingularHZero

/-!
# The boundary homomorphism of a pair

Relative cycles are chains in the ambient space. Lift their boundaries
uniquely to the intersection. If the larger member of the pair is
contractible, this detects relative boundaries in all positive degrees.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open Ambient (H)

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {O U V : Set X}

def BoundaryRep (z : Chain (n+1) X) (x : H n (U ∩ O : Set X)) : Prop :=
  ∃ a : Chain n (U ∩ O : Set X), push n (.subtypeVal _) a = d n z ∧ Represents a x

theorem BoundaryRep.unique {z : Chain (n+1) X} {x y : H n (U ∩ O : Set X)}
    (hx : BoundaryRep z x) (hy : BoundaryRep z y) : x = y := by
  obtain ⟨a,ha,ax⟩ := hx
  obtain ⟨b,hb,by'⟩ := hy
  have h : a = b := push_injective n (f := .subtypeVal _) Subtype.val_injective
    (ha.trans hb.symm)
  exact (h ▸ ax : Represents b x).unique by'

theorem BoundaryRep.exists (z : cycles (n+1) O U) :
    ∃ x : H n (U ∩ O : Set X), BoundaryRep z.val x := by
  obtain ⟨a,ha⟩ := ((Inside.boundary z.property.1).inter (mem_relative.mp z.property.2)).lift
  cases n with
  | zero => exact ⟨_,a,ha,represents_zero_dim a⟩
  | succ n =>
    have h : d n a = 0 := by
      apply push_injective n (f := .subtypeVal (U ∩ O)) Subtype.val_injective
      rw [← d_push,ha,d_d,map_zero]
    exact ⟨_,a,ha,represents_class ⟨a,h⟩⟩

def boundaryClass (n : ℕ) (O U : Set X) : cycles (n+1) O U →+ H n (U ∩ O : Set X) where
  toFun z := (BoundaryRep.exists z).choose
  map_zero' := (BoundaryRep.exists 0).choose_spec.unique
    ⟨0,by rw [AddSubgroup.coe_zero,map_zero,map_zero],Represents.zero⟩
  map_add' z w := by
    apply (BoundaryRep.exists (z+w)).choose_spec.unique
    obtain ⟨a,ha,ax⟩ := (BoundaryRep.exists z).choose_spec
    obtain ⟨b,hb,by'⟩ := (BoundaryRep.exists w).choose_spec
    exact ⟨a+b,by rw [AddSubgroup.coe_add,map_add,map_add,ha,hb],ax.add by'⟩

theorem boundaryClass_spec (z : cycles (n+1) O U) :
    BoundaryRep z.val (boundaryClass n O U z) := (BoundaryRep.exists z).choose_spec

theorem boundaryClass_eq (z : cycles (n+1) O U) {x : H n (U ∩ O : Set X)}
    (a : Chain n (U ∩ O : Set X)) (ha : push n (.subtypeVal _) a = d n z.val)
    (h : Represents a x) : boundaryClass n O U z = x :=
  (boundaryClass_spec z).unique ⟨a,ha,h⟩

theorem boundaryClass_zero_iff (z : cycles (n+1) O U) :
    boundaryClass n O U z = 0 ↔
      ∃ a : Chain (n+1) X, Inside (U ∩ O) a ∧ d n a = d n z.val := by
  obtain ⟨a,ha,hx⟩ := boundaryClass_spec z
  rw [hx.zero_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,Inside.included b,by rw [d_push,ha]⟩
  · rintro ⟨b,hb,he⟩
    obtain ⟨c,rfl⟩ := hb.lift
    rw [d_push,← ha] at he
    exact ⟨c,push_injective _ (f := .subtypeVal _) Subtype.val_injective he⟩

theorem fill_inside [ContractibleSpace U] {a : Chain (n+1) X}
    (ha : Inside U a) (hz : d n a = 0) : ∃ b, Inside U b ∧ d (n+1) b = a := by
  have : Subsingleton (H (n+1) U) := contractible_homology _ _
  obtain ⟨v,rfl⟩ := ha.lift
  rw [d_push] at hz
  have hv : d n v = 0 := push_injective _ (f := .subtypeVal _) Subtype.val_injective
    (hz.trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := (represents_class (⟨v,hv⟩ : Cycles n U)).zero_iff.mp (Subsingleton.elim _ _)
  exact ⟨_,Inside.included w,by rw [d_push,hw]⟩

theorem boundaryClass_bounds [ContractibleSpace U] (z : cycles (n+1) O U) :
    boundaryClass n O U z = 0 ↔ z.val ∈ bounds (n+1) O U := by
  rw [boundaryClass_zero_iff,mem_bounds]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨b,hb,hd⟩ := fill_inside (Inside.sub z.property.1 (ha.mono inter_subset_left))
      (by rw [map_sub,he,sub_self])
    exact ⟨z.property.1,b,hb,by rw [hd,sub_sub_cancel]; exact ha.mono inter_subset_right⟩
  · rintro ⟨hz,b,hb,he⟩
    exact ⟨_,(hz.sub hb.boundary).inter he,by rw [map_sub,d_d,sub_zero]⟩

theorem boundaryClass_surjective [ContractibleSpace U] :
    Function.Surjective (boundaryClass (n+1) O U) := by
  intro x
  obtain ⟨a,ha⟩ := represented x
  obtain ⟨z,hz,hd⟩ := fill_inside ((Inside.included a).mono inter_subset_left)
    (by rw [d_push,ha.cycle,map_zero])
  have ho : Inside O (d (n+1) z) := hd ▸ (Inside.included a).mono inter_subset_right
  exact ⟨⟨z,hz,ho⟩,boundaryClass_eq _ a hd.symm ha⟩

theorem boundaryClass_natural (h : U ⊆ V) (z : cycles (n+1) O U) :
    boundaryClass n O V ⟨z.val,cycles_mono h z.property⟩ =
      Ambient.push n (.inclusion (inter_subset_inter_left O h)) (boundaryClass n O U z) := by
  obtain ⟨a,ha,hx⟩ := boundaryClass_spec z
  refine boundaryClass_eq _ _ ?_ (hx.push _)
  rw [← push_comp]
  exact ha

end TwoLink.External.Diag
