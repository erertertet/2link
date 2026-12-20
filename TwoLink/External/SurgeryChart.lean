module

public import TwoLink.External.SurgeryPolar

/-!
# Surgery along a product neighborhood

Keep the complement of the core and glue in the whole dual tube.
The polar transition identifies precisely the complements of the two
cores. Compact subcylinders separate the new core from old points
outside the given neighborhood.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Topology TopologicalSpace Filter

/-- A product neighborhood of an embedded p-sphere of codimension q+1. -/
structure Tube (X : Type) [TopologicalSpace X] (p q : ℕ) where
  map : Patch p q → X
  emb : IsOpenEmbedding map

namespace Tube

variable {X : Type} [TopologicalSpace X] {p q : ℕ} (T : Tube X p q)

def core (x : Sphere p) := T.map (x,0)

theorem core_compact : IsCompact (range T.core) :=
  isCompact_range (T.emb.continuous.comp (continuous_id.prodMk continuous_const))

lemma map_core_iff {z : Patch p q} : T.map z ∈ range T.core ↔ z.2 = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    exact congrArg Prod.snd (T.emb.injective hx.symm)
  · intro h
    exact ⟨z.1,congrArg T.map (Prod.ext rfl h.symm)⟩

variable [T2Space X]

def old : Opens X := ⟨(range T.core)ᶜ,T.core_compact.isClosed.isOpen_compl⟩

lemma map_mem_old {z : Patch p q} : T.map z ∈ T.old ↔ z.2 ≠ 0 := not_congr T.map_core_iff

instance patchNonempty : Nonempty (Patch p q) := ⟨(pole p,0)⟩

instance oldNonempty : Nonempty T.old :=
  ⟨⟨T.map (pole p,(pole q).val),T.map_mem_old.mpr
    (norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere (pole q)).trans_ne one_ne_zero))⟩⟩

def incl := T.old.openPartialHomeomorphSubtypeCoe T.oldNonempty

omit [T2Space X] in section

def coord := T.emb.toOpenPartialHomeomorph T.map

theorem coord_target : T.coord.target = range T.map := T.emb.toOpenPartialHomeomorph_target _

theorem coord_left (z : Patch p q) : T.coord.symm (T.map z) = z :=
  T.emb.toOpenPartialHomeomorph_left_inv T.map

theorem coord_right {x : X} (hx : x ∈ range T.map) : T.map (T.coord.symm x) = x :=
  T.emb.toOpenPartialHomeomorph_right_inv T.map hx

end

def exchange : OpenPartialHomeomorph T.old (Patch q p) :=
  T.incl.trans (T.coord.symm.trans (polar p q))

lemma source {x : T.old} : x ∈ T.exchange.source ↔ x.val ∈ range T.map := by
  constructor
  · intro hx
    rw [← T.coord_target]
    exact hx.2.1
  · intro hx
    refine ⟨mem_univ _,show x.val ∈ T.coord.target by rwa [T.coord_target],?_⟩
    change (T.coord.symm x.val).2 ≠ 0
    rw [← T.map_mem_old,T.coord_right hx]
    exact x.property

lemma target {z : Patch q p} : z ∈ T.exchange.target ↔ z.2 ≠ 0 := by
  constructor
  · intro hz
    exact hz.1.1
  · intro hz
    refine ⟨⟨hz,mem_univ _⟩,?_⟩
    change T.map (flip z) ∈ T.incl.target
    rw [incl,Opens.openPartialHomeomorphSubtypeCoe_target]
    exact T.map_mem_old.mpr (flip_nonzero hz)

theorem exchange_eq (x : T.old) : T.exchange x = flip (T.coord.symm x.val) := rfl

lemma exchange_map (z : Patch p q) (h : T.map z ∈ T.old) :
    T.exchange ⟨T.map z,h⟩ = flip z := by
  rw [T.exchange_eq,Subtype.coe_mk,T.coord_left]

theorem exchange_symm_eq {z : Patch q p} (h : z.2 ≠ 0) :
    (T.exchange.symm z).val = T.map (flip z) := by
  have hm := T.map_mem_old.mpr (flip_nonzero h)
  have hs := (T.source (x := ⟨_,hm⟩)).mpr ⟨_,rfl⟩
  have he := T.exchange.left_inv hs
  rw [T.exchange_map,flip_flip h] at he
  exact congrArg Subtype.val he

abbrev Result := OpenJoin.Space T.exchange

def keep : T.old → T.Result := OpenJoin.left T.exchange
def insert : Patch q p → T.Result := OpenJoin.right T.exchange

theorem keep_open : IsOpenEmbedding T.keep := OpenJoin.left_open _
theorem insert_open : IsOpenEmbedding T.insert := OpenJoin.right_open _

theorem cover (z : T.Result) : z ∈ range T.keep ∨ z ∈ range T.insert :=
  OpenJoin.cover _ _

theorem keep_eq_insert {x : T.old} {z : Patch q p} :
    T.keep x = T.insert z ↔ z.2 ≠ 0 ∧ x.val = T.map (flip z) := by
  rw [keep,insert,eq_comm,OpenJoin.right_eq_left,T.target]
  refine and_congr_right fun h => ?_
  rw [← Subtype.val_inj,T.exchange_symm_eq h,eq_comm]

lemma keep_map (z : Patch p q) (h : T.map z ∈ T.old) :
    T.keep ⟨T.map z,h⟩ = T.insert (flip z) := by
  have hz := T.map_mem_old.mp h
  rw [keep_eq_insert,flip_flip hz]
  exact ⟨flip_nonzero hz,rfl⟩

lemma closed_cylinder (r : ℝ) :
    IsClosed (T.map '' (univ ×ˢ Metric.closedBall 0 r)) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image T.emb.continuous).isClosed

instance hausdorff : T2Space T.Result := by
  apply OpenJoin.hausdorff
  intro x hx y hy
  let K := T.map '' (univ ×ˢ Metric.closedBall 0 1)
  have hm : x.val ∈ Kᶜ :=
    fun ⟨z,_,hz⟩ => hx (T.source.mpr ⟨z,hz⟩)
  have hz : y.2 = 0 := not_ne_iff.mp (fun h => hy (T.target.mpr h))
  have hr : ‖y.2‖ < 1 := by simp [hz]
  refine ⟨Subtype.val ⁻¹' Kᶜ,
    ((T.closed_cylinder 1).isOpen_compl.preimage continuous_subtypeVal).mem_nhds hm,
    {w | ‖w.2‖ < 1},(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hr,?_⟩
  intro z hu hs hn
  have h : ‖(T.exchange z).2‖ < 1 := hn
  rw [T.exchange_eq,norm_flip] at h
  apply hu
  exact ⟨T.coord.symm z.val,⟨mem_univ _,Metric.mem_closedBall.mpr
    (by rw [dist_zero_right]; exact h.le)⟩,T.coord_right (T.source.mp hs)⟩

end Tube
end TwoLink.External.SurgerySpace
