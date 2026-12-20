module

public import TwoLink.External.SingularSupport

/-!
# Relative cycles with support in an open set

Keep chains in the ambient space throughout. For a fixed subspace O
and open U, the relative pair is (U, U ∩ O). A cycle in degree zero
has no boundary condition. In higher degrees its boundary must be
supported in O. Subdivision preserves support and relative classes.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter

variable {X ι : Type} [TopologicalSpace X] {n : ℕ}
    {O U V : Set X} {a b : Chain n X}

def supported (n : ℕ) (U : Set X) : AddSubgroup (Chain n X) where
  carrier := {z | Inside U z}
  zero_mem' := Inside.zero
  add_mem' := Inside.add
  neg_mem' := Inside.neg

def relative (O : Set X) : (n : ℕ) → AddSubgroup (Chain n X)
  | 0 => ⊤
  | k+1 => (supported k O).comap (d k)

def cycles (n : ℕ) (O U : Set X) := supported n U ⊓ relative O n

theorem mem_cycles : a ∈ cycles n O U ↔ Inside U a ∧ a ∈ relative O n := Iff.rfl

theorem mem_relative {z : Chain (n+1) X} : z ∈ relative O (n+1) ↔ Inside O (d n z) := Iff.rfl

theorem supported_relative (ha : Inside O a) : a ∈ relative O n := by
  cases n with
  | zero => trivial
  | succ n => exact ha.boundary

theorem cycles_mono (h : U ⊆ V) : cycles n O U ≤ cycles n O V := by
  intro a ha
  exact ⟨Inside.mono ha.1 h,ha.2⟩

theorem d_cycle {z : Chain (n+1) X} (hz : Inside U z) : d n z ∈ cycles n O U := by
  refine ⟨hz.boundary,?_⟩
  cases n with
  | zero => trivial
  | succ n => apply mem_relative.mpr; rw [d_d]; exact Inside.zero

/-- Relative boundaries within the prescribed support. -/
def bounds (n : ℕ) (O U : Set X) :=
  (supported n (U ∩ O)) ⊔ (supported (n+1) U).map (d n)

theorem mem_bounds : a ∈ bounds n O U ↔
    Inside U a ∧ ∃ w : Chain (n+1) X, Inside U w ∧ Inside O (a - d n w) := by
  rw [bounds,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩
    change Inside (U ∩ O) v at hv
    change Inside U w at hw
    exact ⟨(hv.mono inter_subset_left).add hw.boundary,w,hw,by
      rw [add_sub_cancel_right]; exact hv.mono inter_subset_right⟩
  · rintro ⟨ha,w,hw,hz⟩
    exact ⟨_,(ha.sub hw.boundary).inter hz,_,⟨w,hw,rfl⟩,sub_add_cancel _ _⟩

theorem bounds_mono (h : U ⊆ V) : bounds n O U ≤ bounds n O V := by
  intro a ha
  obtain ⟨ha,w,hw,hz⟩ := mem_bounds.mp ha
  exact mem_bounds.mpr ⟨ha.mono h,w,hw.mono h,hz⟩

theorem bounds_cycles : bounds n O U ≤ cycles n O U := by
  intro a ha
  obtain ⟨ha,w,hw,hz⟩ := mem_bounds.mp ha
  exact ⟨ha,by
    rw [← sub_add_cancel a (d n w)]
    exact (relative O n).add_mem (supported_relative hz) (d_cycle (O := O) hw).2⟩

theorem bounds_off (ha : Inside U a) (ho : Inside O a) : a ∈ bounds n O U :=
  le_sup_left (a := supported n (U ∩ O)) (ha.inter ho)

theorem bounds_d {z : Chain (n+1) X} (hz : Inside U z) : d n z ∈ bounds n O U :=
  le_sup_right (a := supported n (U ∩ O)) (show d n z ∈ (supported (n+1) U).map (d n) from
    ⟨z,hz,rfl⟩)

theorem iter_inside (ha : Inside U a) (t : ℕ) : Inside U (iter n t a) := by
  obtain ⟨z,rfl⟩ := ha.lift
  rw [iter_push]
  exact Inside.included _

theorem homotopy_inside (ha : Inside U a) : Inside U (homotopy n a) := by
  obtain ⟨z,rfl⟩ := ha.lift
  rw [homotopy_push]
  exact Inside.included _

theorem subdiv_cycle (ha : a ∈ cycles n O U) (t : ℕ) : iter n t a ∈ cycles n O U := by
  refine ⟨iter_inside ha.1 t,?_⟩
  cases n with
  | zero => trivial
  | succ n =>
    apply mem_relative.mpr
    rw [d_iter]
    exact iter_inside (mem_relative.mp ha.2) _

theorem class_sd (ha : a ∈ cycles n O U) : a - sd n a ∈ bounds n O U := by
  cases n with
  | zero => rw [sd_zero,sub_self]; exact zero_mem _
  | succ n =>
    apply mem_bounds.mpr
    refine ⟨Inside.sub ha.1 (iter_inside ha.1 1),_,homotopy_inside ha.1,?_⟩
    rw [d_homotopy,sub_sub_cancel]
    exact homotopy_inside (mem_relative.mp ha.2)

theorem class_iter (ha : a ∈ cycles n O U) (t : ℕ) : a - iter n t a ∈ bounds n O U := by
  induction t with
  | zero => rw [iter_zero,sub_self]; exact zero_mem _
  | succ t ih =>
    have hs := (bounds n O U).add_mem ih (class_sd (subdiv_cycle ha t))
    rwa [sub_add_sub_cancel,← iter_succ] at hs

theorem subdiv_small (ha : Inside U a) {S : ι → Set X} (ho : ∀ i, IsOpen (S i))
    (hc : ∀ x ∈ U, ∃ i, x ∈ S i) : ∀ᶠ t in atTop, Singular.Small S (iter n t a) := by
  obtain ⟨z,rfl⟩ := ha.lift
  let f := ContinuousMap.subtypeVal U
  have h := eventually_small (U := fun i => f ⁻¹' S i)
    (fun i => (ho i).preimage f.continuous) (fun x => hc x.val x.property) z
  filter_upwards [h] with t ht
  rw [iter_push]
  apply On.push_of
  intro σ hσ
  obtain ⟨i,hi⟩ := ht σ hσ
  exact ⟨i,range_subset_iff.mpr fun x => hi (mem_range_self x)⟩

end TwoLink.External.Diag
