module

public import TwoLink.External.ExteriorPush
public import TwoLink.External.ComplementFinite

/-!
# Compact cores from finitely many local changes

For each deleted point, find a chart deformation whose endpoint limits
miss a neighborhood of that point. The deformations preserve every
previously cleared part of the deleted locus, so compactness gives a
finite composition with image in a compact subset of the complement.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open scoped Topology unitInterval
open Function Set Filter Metric Topology

variable {X : Type} [TopologicalSpace X] {O U V : Set X} {a : O}

lemma Push.union (h : Push O a U) (k : Push O a V) : Push O a (U ∪ V) := by
  obtain ⟨f,⟨H⟩,hf⟩ := h
  obtain ⟨g,⟨G⟩,hg⟩ := k
  refine ⟨g.comp f,⟨G.trans (H.compContinuousMap g)⟩,?_⟩
  intro K hk
  obtain ⟨L,hl,hl',hn⟩ := hf K hk
  obtain ⟨M,hm,hm',ho⟩ := hg L hl
  refine ⟨M,hm,fun y hy => hm' _ (hl' y hy),?_⟩
  intro z hz
  have h₁ := ho hz
  have h₂ := hn ⟨h₁.1,hz.2⟩
  exact ⟨h₂.1,fun h => h.elim h₂.2 h₁.2⟩

lemma push_empty (O : Set X) (a : O) : Push O a ∅ := by
  refine ⟨ContinuousMap.id _,⟨ContinuousMap.HomotopyRel.refl _ _⟩,fun K hk => ?_⟩
  exact ⟨K,hk,fun _ h => h,fun _ h => ⟨h.1,notMem_empty _⟩⟩

lemma push_finite {ι : Type} (U : ι → Set X) (h : ∀ i, Push O a (U i)) (J : Finset ι) :
    Push O a (⋃ i ∈ J, U i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using push_empty O a
  | @insert i J hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i).union ih

theorem compact_core [CompactSpace X] (ho : IsOpen O) (a : O)
    (h : ∀ x ∉ O, ∃ W, IsOpen W ∧ x ∈ W ∧ Push O a W) :
    HasCompactCore O := by
  choose W hw hx hp using fun x : ↥(Oᶜ) => h x.val x.property
  have hc : Oᶜ ⊆ ⋃ i, W i := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩
  obtain ⟨J,hJ⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover W hw hc
  obtain ⟨f,hf,hh⟩ := push_finite W hp J
  obtain ⟨K,hK,hk,hn⟩ := hh univ isCompact_univ
  have hsub : K ⊆ O := by
    intro x hx
    by_contra he
    exact (hn ⟨hx,he⟩).2 (hJ he)
  refine ⟨Subtype.val ⁻¹' K,a,f,?_,?_,hf⟩
  · apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [Subtype.image_preimage_coe,inter_eq_right.mpr hsub]
  · rintro _ ⟨x,rfl⟩
    exact hk _ (mem_univ x.val)

end TwoLink.External.Exterior
