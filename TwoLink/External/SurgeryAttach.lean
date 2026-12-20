module

public import TwoLink.External.SurgeryLoop

/-!
# Extending a representation over the new tube

Restriction to the common region identifies representations of the new
fundamental group with representations of the old one that are trivial
on the surgery core. Use a parallel copy of the core for necessity and
the whole punctured tube for sufficiency.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Function Set Topology
open scoped unitInterval

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {P : Type} [Group P] {p q : ℕ}

namespace Tube

variable (T : Tube X p q)

def spine : C(Sphere p,X) :=
  ⟨T.core,T.emb.continuous.comp (continuous_id.prodMk continuous_const)⟩

def fullMap : C(Patch p q,X) := ⟨T.map,T.emb.continuous⟩

theorem shrink (f : C(A,Patch p q)) :
    (T.fullMap.comp f).Homotopic (T.spine.comp (ContinuousMap.fst.comp f)) := by
  refine ⟨{
    toFun := fun z => T.map ((f z.2).1, (1 - z.1.val) • (f z.2).2)
    continuous_toFun := T.emb.continuous.comp ?_
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · exact (f.continuous.comp continuous_snd).fst.prodMk
      ((continuous_const.sub continuous_fst.subtypeVal).smul (f.continuous.comp continuous_snd).snd)
  · simp [fullMap]
  · simp [spine]
    rfl

theorem kills_inside {x : X} {φ : FundamentalGroup X x →* P} (h : Kills φ T.spine)
    {u : C(A,X)} (hu : range u ⊆ range T.map) : Kills φ u := by
  obtain ⟨f,hf⟩ := VK.lift_map (u := T.fullMap) T.emb.isEmbedding u hu
  subst u
  exact (h.precomp _).homotopic (T.shrink f).symm

end Tube

variable [T2Space X] {T : Tube X p q}

namespace Domain

variable (D : Domain T A B)

abbrev join : C(D.Punctured,B) := D.other D.incl_open D.incl_range

theorem join_spec (z : D.Punctured) : D.dst (D.join z) = T.transfer (D.src (D.incl z)) :=
  D.next_spec D.incl_range z

theorem join_open : IsOpenEmbedding D.join := D.next_open D.incl_open D.incl_range

theorem join_range : range D.join = (range D.after.core)ᶜ := D.next_range D.incl_range

def common : C(Sphere p × Deleted q,D.Punctured) where
  toFun z := ⟨D.before.overlap z,by
    change D.src (D.before.map (z.1,z.2.val)) ∈ T.old
    rw [D.before_spec]
    exact T.map_mem_old.mpr z.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact D.before.overlap_open.continuous

theorem common_open : IsOpenEmbedding D.common :=
  IsOpenEmbedding.of_comp D.common D.incl_open D.before.overlap_open

theorem common_new (z : Sphere p × Deleted q) :
    D.join (D.common z) = D.after.map (flip (z.1,z.2.val)) := by
  apply D.dst_emb.injective
  rw [D.join_spec,D.after_spec]
  change T.transfer (D.src (D.before.map (z.1,z.2.val))) = _
  rw [D.before_spec,T.transfer_map (show (z.1,z.2.val).2 ≠ 0 from z.2.property)]

theorem common_range : range D.common = D.join ⁻¹' range D.after.map := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(D.common_new w).symm⟩
  rintro ⟨b,hb⟩
  have he : T.transfer (D.src (D.incl z)) = T.insert b := by
    rw [← D.join_spec,← hb,D.after_spec]
  rw [T.transfer_eq (D.off D.incl_range z)] at he
  obtain ⟨hn,he⟩ := T.keep_eq_insert.mp he
  refine ⟨((flip b).1,⟨(flip b).2,flip_nonzero hn⟩),?_⟩
  apply D.incl_open.injective
  apply D.src_emb.injective
  exact (D.before_spec (flip b)).trans he.symm

theorem extend [PathConnectedSpace D.Punctured] (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : D.Punctured) {φ : FundamentalGroup A (D.incl a) →* P}
    (h : Kills φ D.before.spine) :
    ∃ ψ : FundamentalGroup B (D.join a) →* P,
      φ.comp (FundamentalGroup.map D.incl a) = ψ.comp (FundamentalGroup.map D.join a) := by
  have := sphere_connected hp
  have := deleted_connected hq
  let d := Classical.choice (inferInstance : Nonempty (Sphere p × Deleted q))
  have hm : Kills φ (D.incl.comp D.common) :=
    D.before.kills_inside h (by rintro _ ⟨z,rfl⟩; exact ⟨(z.1,z.2.val),rfl⟩)
  let r := PathConnectedSpace.somePath (D.common d) a
  exact PathCover.extend D.join_open D.after.emb.isOpen_range (D.after.full D.join_range)
    D.common_open.isEmbedding D.common_range r _ (hm.pull d r)

theorem restrict [PathConnectedSpace D.Punctured] (hq : 2 ≤ q) (a : D.Punctured)
    {φ : FundamentalGroup A (D.incl a) →* P} {ψ : FundamentalGroup B (D.join a) →* P}
    (he : φ.comp (FundamentalGroup.map D.incl a) = ψ.comp (FundamentalGroup.map D.join a)) :
    Kills φ D.before.spine := by
  have := simplyConnected_sphere hq
  let c := Classical.choice (inferInstance : Nonempty (Sphere q))
  let b : Deleted q := ⟨c.val,norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere c).trans_ne one_ne_zero)⟩
  let r : C(Sphere p,Sphere p × Deleted q) := ⟨fun u => (u,b),continuous_id.prodMk continuous_const⟩
  let k := D.common.comp r
  have h : Kills ψ (D.join.comp k) := by
    apply D.after.kills_inside Kills.simple
    rintro _ ⟨z,rfl⟩
    exact ⟨_,(D.common_new (r z)).symm⟩
  have hk : Kills (φ.comp (FundamentalGroup.map D.incl a)) k := he.symm ▸ h.pull
  let f : C(Sphere p,Patch p q) := ⟨fun u => (u,c.val),continuous_id.prodMk continuous_const⟩
  exact hk.push.homotopic (D.before.shrink f)

theorem onto [PathConnectedSpace D.Punctured] (hp : 1 ≤ p) (hq : 2 ≤ q) (a : D.Punctured) :
    Surjective (FundamentalGroup.map D.join a) :=
  PathCover.surjective D.join_open D.after.emb.isOpen_range (D.after.full D.join_range)
    (D.after.inter_connected D.join_range (by omega) hp) (D.after.map_simple hq) a

end Domain
end TwoLink.External.SurgerySpace
