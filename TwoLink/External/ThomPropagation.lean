module

public import TwoLink.External.ThomGlue

/-!
# Propagation of relative exactness along the removed set

A local one-cocycle on the complement is exact if the identity of that
complement can be deformed into a region of exactness. For a punctured
product chart one can shrink about any point of its core, so the locus
of relative exactness is both open and closed on the core.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular Set Hur CategoryTheory
open scoped unitInterval

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A]
    {U V O D : Set Y} {b : Simplex 1 Y → A} {c : Chain 2 Y →+ A}

theorem OneCocycle.boundary (hb : OneCocycle b) (v : Chain 2 Y) : lift b (d 1 v) = 0 := by
  have he : (lift b).comp (d 1) = 0 := by
    apply chain_ext
    intro τ
    rw [AddMonoidHom.comp_apply,← δ_eq,hb τ (subset_univ _)]
    rfl
  exact DFunLike.congr_fun he v

/-- The subspace U deforms within itself into V. -/
def Shrinks (U V : Set Y) : Prop :=
  ∃ f : C(U,U), (ContinuousMap.id U).Homotopic f ∧ ∀ x, (f x).val ∈ V

theorem OneOn.shrink (hb : OneOn b U) (hp : IsPathConnected U)
    (h : Shrinks U V) {t : Y → A} (ht : ExactOn b V t) : ∃ r, ExactOn b U r := by
  obtain ⟨f,⟨H⟩,hf⟩ := h
  have := isPathConnected_iff_pathConnectedSpace.mp hp
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  apply (exact_on_iff b U).mpr
  apply hb.inc.potential x
  intro p
  let z : Cycles 0 U := ⟨single (edge p),by
    change d 0 (single (edge p)) = 0
    rw [d_edge,face_edge_zero,face_edge_one,sub_self]⟩
  have hz : classOf 0 z = classOf 0 (pushCycles 0 f z) := by
    rw [← push_classOf,← Ambient.push_homotopy 1 H,Ambient.push_id]
  obtain ⟨v,hv⟩ := (class_eq_iff _ _).mp hz
  have hzero := hb.inc.boundary v
  rw [hv,map_sub,pushCycles_val] at hzero
  change lift (pull b (Thom.inc U)) (single (edge p)) -
    lift (pull b (Thom.inc U)) (push 1 f (single (edge p))) = 0 at hzero
  rw [push_single,lift_single,lift_single,sub_eq_zero] at hzero
  rw [hzero]
  change b ((Thom.inc U).comp (f.comp (edge p))) = 0
  rw [ht _ (range_subset_iff.mpr fun u => hf _),diff]
  simp

theorem transfer (h : Regular O) (hp : Primitive c U b) (hc : Vanish c O)
    (hu : IsOpen U) (hconn : IsPathConnected (U ∩ O))
    (sh : ∀ x ∈ U, x ∉ O → ∀ W : Set Y, IsOpen W → x ∈ W → Shrinks (U ∩ O) W)
    {x : Y} (hx : x ∈ U) (ho : x ∉ O) (ha : At c O x) :
    Relative c O U := by
  obtain ⟨V,hV,hxV,p,hp',hz⟩ := ha
  obtain ⟨W,hW,hxW,hs,hsim,_⟩ := h.2 x ho (U ∩ V) (hu.inter hV) ⟨hx,hxV⟩
  have := hsim.simplyConnectedSpace
  obtain ⟨r,hr⟩ := (exact_on_iff _ W).mpr
    (((hp.sub hp').mono hs).inc.exact_of_simple)
  have he : ExactOn b (W ∩ O) r := by
    intro e he
    have ht := hr e (he.trans inter_subset_left)
    have hsub : W ⊆ V := hs.trans inter_subset_right
    rwa [Pi.sub_apply,hz e (he.trans (inter_subset_inter hsub Subset.rfl)),sub_zero] at ht
  have hs' : Shrinks (U ∩ O) (W ∩ O) := by
    obtain ⟨f,hf,hg⟩ := sh x hx ho W hW hxW
    exact ⟨f,hf,fun z => ⟨hg z,(f z).property.2⟩⟩
  obtain ⟨t,ht⟩ := (hp.restrict hc).shrink hconn hs' he
  exact hp.relative ht

def Patch (O : Set Y) (x : Y) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ ContractibleSpace U ∧ IsPathConnected (U ∩ O) ∧
    ∀ z ∈ U, z ∉ O → ∀ W : Set Y, IsOpen W → z ∈ W → Shrinks (U ∩ O) W

theorem contractible_zero (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (Ambient.H₂ X) := by
  obtain ⟨x,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  have h : Subsingleton (Ambient.H₂ Unit) := ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) 2 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide))
  let p := ContinuousMap.const X ()
  let q := ContinuousMap.const Unit x
  have hz (z : Ambient.H₂ X) : z = 0 := by
    rw [← Ambient.push_id 2 z,Ambient.push_homotopy 2 H]
    change Ambient.push 2 (q.comp p) z = _
    rw [Ambient.push_comp,h.elim (Ambient.push 2 p z) 0,map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

variable {J : ModuleCat.{0} ℤ} [Injective J] {q : Chain 2 Y →+ J}

theorem contractible_primitive (hc : Closed q) (U : Set Y) [ContractibleSpace U] :
    ∃ b, Primitive q U b := by
  have h := primitive_contractible (f := inc U) Topology.IsEmbedding.subtypeVal q hc
    (contractible_zero U)
  rwa [inc_range] at h

/-- A connected component of the removed set only needs a single point
of relative exactness. -/
theorem propagate [PreconnectedSpace X] (f : C(X,Y)) (h : Regular O)
    (hc : Closed q) (hv : Vanish q O) (ho : ∀ x, f x ∉ O)
    (hp : ∀ x, At q O (f x) ∨ Patch O (f x)) (hx : ∃ x, At q O (f x)) :
    ∀ x, At q O (f x) := by
  let S := {x | At q O (f x)}
  have hopen : IsOpen S := open_at.preimage f.continuous
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro x hex
    obtain ⟨U,hu,hxu,ht,hp',sh⟩ := (hp x).resolve_left hex
    obtain ⟨b,hb⟩ := contractible_primitive hc U
    refine ⟨f ⁻¹' U,?_,hu.preimage f.continuous,hxu⟩
    intro y hy hy'
    exact hex ⟨U,hu,hxu,transfer h hb hv hu hp' sh hy (ho y) hy'⟩
  have hwhole : S = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ hx
  exact fun x => show x ∈ S from hwhole.symm ▸ mem_univ x

end TwoLink.External.Thom
