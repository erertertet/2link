module

public import TwoLink.External.DiagPair
public import TwoLink.External.DiagGlue
public import TwoLink.External.SingularCutProduct

/-!
# Local computations for codimension five

For a contractible chart whose punctured part retracts to a four-sphere,
the relative groups vanish through degree four. In degree five the
boundary, followed by radial projection, gives an integral index.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open Ambient (H)
open Singular.SphereCharts

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {O U V : Set X}

theorem first_cover (c : Cover X) [ContractibleSpace c.U] [ContractibleSpace c.V]
    {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv c.W Y) : Subsingleton (H 1 X) := by
  have : Subsingleton (H 1 c.U) := contractible_homology _ _
  have : Subsingleton (H 1 c.V) := contractible_homology _ _
  have he (x : H 1 X) : c.δ 0 x = 0 := by
    apply Product.hzero_injective e c.left
    rw [map_zero]
    exact ((c.mem_range_δ (c.δ 0 x)).mp ⟨x,rfl⟩).1
  exact ⟨fun a b => c.δ_injective (n:=0) ((he a).trans (he b).symm)⟩

theorem first_sphere (k : ℕ) : Subsingleton (H 1 (Sphere (k+2))) := by
  have : PathConnectedSpace (Sphere (k+1)) := Product.connected_sphere k
  exact first_cover (cover (k+2)) (lower (k+1))

theorem sphere_low {k : ℕ} (h : n+1 < k) : Subsingleton (H (n+1) (Sphere k)) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
    exact first_sphere l
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have := ih (k := k) (by omega)
      exact (shift k n).injective.subsingleton

theorem boundaryClass_push (z : cycles (n+1) O U) :
    Ambient.push n (.inclusion (inter_subset_left (s := U) (t := O)))
      (boundaryClass n O U z) = 0 := by
  obtain ⟨a,ha,hx⟩ := boundaryClass_spec z
  obtain ⟨b,hb⟩ := Inside.lift z.property.1
  apply (hx.push _).zero_iff.mpr
  refine ⟨b,push_injective _ (f := .subtypeVal U) Subtype.val_injective ?_⟩
  rw [← d_push,hb,← push_comp]
  exact ha.symm

theorem vanish_zero [ContractibleSpace U] (ho : (U ∩ O).Nonempty) :
    cycles 0 O U ≤ bounds 0 O U := by
  intro z hz
  obtain ⟨v,hv⟩ := Inside.lift hz.1
  obtain ⟨p,hp,hp'⟩ := ho
  let f := ContinuousMap.const U (⟨p,hp⟩ : U)
  have he := maps_eq_zero_dim (f := .id U) (g := f)
    (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
  obtain ⟨w,hw⟩ := ((represents_zero_dim v).eq_iff ((represents_zero_dim v).push f)).mp
    (by rw [← he,Ambient.push_id])
  apply mem_bounds.mpr
  refine ⟨hz.1,_,Inside.included w,?_⟩
  rw [d_push,hw,map_sub,hv,sub_sub_cancel,← push_comp]
  let g := ContinuousMap.const U (⟨p,hp'⟩ : O)
  have hi := Inside.included (push 0 g v)
  rw [← push_comp] at hi
  exact hi

variable (e : ContinuousMap.HomotopyEquiv (U ∩ O : Set X) (Sphere 4))

theorem local_vanish [ContractibleSpace U] (hn : n < 5)
    (e : ContinuousMap.HomotopyEquiv (U ∩ O : Set X) (Sphere 4)) :
    cycles n O U ≤ bounds n O U := by
  cases n with
  | zero =>
    exact vanish_zero (Set.nonempty_coe_sort.mp ⟨e.invFun (pole 4)⟩)
  | succ n =>
    intro z hz
    apply (boundaryClass_bounds (⟨z,hz⟩ : cycles (n+1) O U)).mp
    cases n with
    | zero =>
      have : PathConnectedSpace (Sphere 4) := Product.connected_sphere 3
      apply Product.hzero_injective e (.inclusion (inter_subset_left (s := U) (t := O)))
      rw [boundaryClass_push,map_zero]
    | succ n =>
      have : Subsingleton (H (n+1) (Sphere 4)) := sphere_low (by omega)
      exact (induced _ e).injective.subsingleton.elim _ _

def index : cycles 5 O U →+ ℤ :=
  ((induced 4 e).trans (sphereTop 3)).toAddMonoidHom.comp (boundaryClass 4 O U)

theorem index_zero [ContractibleSpace U] (z : cycles 5 O U) :
    index e z = 0 ↔ z.val ∈ bounds 5 O U := by
  rw [← boundaryClass_bounds z]
  exact map_eq_zero_iff _ ((induced 4 e).trans (sphereTop 3)).injective

theorem index_surjective [ContractibleSpace U] : Function.Surjective (index e) :=
  ((induced 4 e).trans (sphereTop 3)).surjective.comp boundaryClass_surjective

end TwoLink.External.Diag
