module

public import TwoLink.External.EngulfCell

/-!
# Compact sets parametrized by finitely many smooth surfaces

The parameter sets are arbitrary compact subsets of the plane. This class
is stable under finite unions, compact restriction, and smooth images.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Function Manifold
open scoped ContDiff Manifold

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  [TopologicalSpace Y] [ChartedSpace (E 5) Y]

def Thin (K : Set X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E 2 → X) (L : ι → Set (E 2)),
    (∀ i, IsCompact (L i) ∧ ∀ z ∈ L i, ContMDiffAt (𝓡 2) (𝓡 5) ∞ (p i) z) ∧
      K = ⋃ i, p i '' L i

/-- A compact relation covered by smooth five-dimensional parameter sets. -/
def Diagram (D : Set (E 5 × E 5)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E 5 → E 5 × E 5) (L : ι → Set (E 5)),
    (∀ i, IsCompact (L i) ∧ ∀ z ∈ L i, ContDiffAt ℝ ∞ (p i) z) ∧
      D = ⋃ i, p i '' L i

def pull (e : Cell X) (p : E 5) (D : Set (E 5 × E 5)) (B : Set X) : Set X :=
  {x | ∃ u v, (u,v) ∈ D ∧ e.map (p + v) ∈ B ∧ x = e.map (p + u)}

namespace Thin

variable {K L : Set X}

lemma compact (h : Thin K) : IsCompact K := by
  obtain ⟨ι,_,p,L,h,rfl⟩ := h
  exact isCompact_iUnion fun i => (h i).1.image_of_continuousOn fun z hz =>
    ((h i).2 z hz).continuousAt.continuousWithinAt

lemma empty : Thin (∅ : Set X) := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,?_⟩
  simp

lemma piece {L : Set (E 2)} (p : E 2 → X) (hL : IsCompact L)
    (hp : ∀ z ∈ L, ContMDiffAt (𝓡 2) (𝓡 5) ∞ p z) : Thin (p '' L) := by
  exact ⟨Unit,inferInstance,fun _ => p,fun _ => L,fun _ => ⟨hL,hp⟩,(iUnion_const _).symm⟩

lemma union (h : Thin K) (g : Thin L) : Thin (K ∪ L) := by
  obtain ⟨ι,_,p,A,h,rfl⟩ := h
  obtain ⟨κ,_,q,B,g,rfl⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p q,Sum.elim A B,?_,?_⟩
  · rintro (i|j)
    · exact h i
    · exact g j
  · simp [iUnion_sum]

lemma iUnion {ι : Type} [Finite ι] {K : ι → Set X} (h : ∀ i, Thin (K i)) :
    Thin (⋃ i, K i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, Thin (⋃ i ∈ S, K i) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (empty (X := X))
  | @insert i S hi ih => simpa [hi] using (h i).union ih

lemma image (h : Thin K) {f : X → Y} (hf : ∀ x ∈ K, ContMDiffAt (𝓡 5) (𝓡 5) ∞ f x) :
    Thin (f '' K) := by
  obtain ⟨ι,_,p,L,h,rfl⟩ := h
  rw [image_iUnion]
  apply iUnion
  intro i
  rw [image_image]
  exact piece _ (h i).1 fun z hz =>
    (hf _ (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩)).comp z ((h i).2 z hz)

lemma inter_closed (h : Thin K) (hL : IsClosed L) : Thin (K ∩ L) := by
  obtain ⟨ι,_,p,A,h,rfl⟩ := h
  rw [iUnion_inter]
  apply iUnion
  intro i
  rw [← image_inter_preimage]
  have hc : ContinuousOn (p i) (A i) := fun z hz => ((h i).2 z hz).continuousAt.continuousWithinAt
  exact piece _ ((h i).1.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (h i).1.isClosed hL) inter_subset_left)
    (fun z hz => (h i).2 z hz.1)

lemma subset [T2Space X] (h : Thin K) (hL : IsCompact L) (hs : L ⊆ K) : Thin L := by
  simpa only [inter_eq_self_of_subset_right hs] using h.inter_closed hL.isClosed

end Thin

end TwoLink.External.Engulf
