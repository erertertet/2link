module

public import TwoLink.External.DiagRelative

/-!
# Splitting relative cycles across an open cover

When lower relative homology vanishes on the overlap, the two parts
of a subdivided cycle can be corrected separately there. This gives
generation by local relative cycles for arbitrary open covers.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter
open scoped Classical

variable {X ι : Type} [TopologicalSpace X] {n : ℕ}
    {O U V W : Set X} {a b : Chain n X}

def Vanish (n : ℕ) (O : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → cycles n O U ≤ bounds n O U

def Lower : ℕ → Set X → Prop
  | 0, _ => True
  | k+1, O => Vanish k O

theorem isolate (ha : Inside U a) (hb : Inside V b) (hs : Inside O (a+b)) :
    ∃ z, Inside (U ∩ V) z ∧ Inside O (a-z) ∧ Inside O (b+z) := by
  let P (σ : Simplex n X) := ¬ range σ ⊆ O
  let z := a.filter P
  have he : Inside O (a-z) := by
    intro σ hσ
    by_contra h
    have h' := Finsupp.mem_support_iff.mp hσ
    rw [sub_apply,show z σ = a σ from Finsupp.filter_apply_pos P a h,sub_self] at h'
    exact h' rfl
  refine ⟨z,?_,he,?_⟩
  · intro σ hσ
    unfold z at hσ
    rw [Finsupp.support_filter] at hσ
    obtain ⟨hσ,hp⟩ := Finset.mem_filter.mp hσ
    refine subset_inter (ha _ hσ) (hb σ ?_)
    by_contra h
    apply hp (hs σ ?_)
    rw [Finsupp.mem_support_iff,add_apply,Finsupp.notMem_support_iff.mp h,add_zero]
    exact Finsupp.mem_support_iff.mp hσ
  · rw [show b+z = a+b-(a-z) by abel]
    exact hs.sub he

theorem correct (hu : IsOpen U) (hv : IsOpen V) (hl : Lower n O)
    (ha : Inside U a) (hb : Inside V b) (hs : a+b ∈ relative O n) :
    ∃ u v, u ∈ cycles n O U ∧ v ∈ cycles n O V ∧ a+b = u+v := by
  cases n with
  | zero => exact ⟨a,b,⟨ha,trivial⟩,⟨hb,trivial⟩,rfl⟩
  | succ n =>
    have he := mem_relative.mp hs
    rw [map_add] at he
    obtain ⟨w,hw,h₁,h₂⟩ := isolate ha.boundary hb.boundary he
    have hr : w ∈ relative O n := by
      rw [← sub_sub_cancel (d n a) w]
      exact (relative O n).sub_mem (d_cycle (O := O) ha).2 (supported_relative h₁)
    obtain ⟨_,p,hp,ht⟩ := mem_bounds.mp
      (show w ∈ bounds n O (U ∩ V) from hl _ (hu.inter hv) ⟨hw,hr⟩)
    refine ⟨a-p,b+p,⟨ha.sub (hp.mono inter_subset_left),?_⟩,
      ⟨hb.add (hp.mono inter_subset_right),?_⟩,by abel⟩
    · apply mem_relative.mpr
      rw [map_sub,← sub_add_sub_cancel (d n a) w]
      exact h₁.add ht
    · apply mem_relative.mpr
      rw [map_add,show d n b + d n p = d n b + w - (w - d n p) by abel]
      exact h₂.sub ht

theorem split_small (hu : IsOpen U) (hv : IsOpen V) (ha : Inside (U ∪ V) a) :
    ∀ᶠ t in atTop, ∃ u v, Inside U u ∧ Inside V v ∧ iter n t a = u + v := by
  let S (i : Bool) := if i then V else U
  have ho (i) : IsOpen (S i) := by cases i; exact hu; exact hv
  have hc : ∀ x ∈ U ∪ V, ∃ i, x ∈ S i := by
    rintro x (hx | hx)
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  filter_upwards [subdiv_small ha ho hc] with t ht
  let z := iter n t a
  let P (σ : Simplex n X) := range σ ⊆ U
  let u := z.filter P
  refine ⟨u,z-u,?_,?_,(add_sub_cancel _ _).symm⟩
  · intro σ hσ
    unfold u at hσ
    rw [Finsupp.support_filter] at hσ
    exact (Finset.mem_filter.mp hσ).2
  · intro σ hσ
    have he := Finsupp.mem_support_iff.mp hσ
    unfold u at he
    rw [sub_apply,Finsupp.filter_apply] at he
    split_ifs at he with hp
    · exact (he (sub_self _)).elim
    · rw [sub_zero] at he
      obtain ⟨i,hi⟩ := ht _ (Finsupp.mem_support_iff.mpr he)
      cases i
      · exact (hp hi).elim
      · exact hi

theorem union_le (hu : IsOpen U) (hv : IsOpen V) (hl : Lower n O)
    {G : AddSubgroup (Chain n X)} (hg : bounds n O (U ∪ V) ≤ G)
    (h₁ : cycles n O U ≤ G) (h₂ : cycles n O V ≤ G) : cycles n O (U ∪ V) ≤ G := by
  intro a ha
  obtain ⟨t,u,v,hu',hv',he⟩ := (split_small hu hv (mem_cycles.mp ha).1).exists
  have hs := (mem_cycles.mp (subdiv_cycle ha t)).2
  rw [he] at hs
  obtain ⟨p,q,hp,hq,he'⟩ := correct hu hv hl hu' hv' hs
  have hz := G.add_mem (hg (class_iter ha t)) (G.add_mem (h₁ hp) (h₂ hq))
  rwa [← he',← he,sub_add_cancel] at hz

theorem compact_support (ha : Inside U a) : ∃ K, IsCompact K ∧ K ⊆ U ∧ Inside K a := by
  let K := ⋃ σ ∈ a.support, range σ
  have hk : IsCompact K := a.support.finite_toSet.isCompact_biUnion
    (fun σ _ => isCompact_range σ.continuous)
  exact ⟨K,hk,iUnion₂_subset ha,fun σ hσ => subset_iUnion₂ (s := fun σ (_ : σ ∈ a.support) => range σ) σ hσ⟩

theorem inside_empty (ha : Inside ∅ a) : a = 0 := by
  ext σ
  by_contra h
  have hσ : σ ∈ a.support := Finsupp.mem_support_iff.mpr h
  exact ha σ hσ (mem_range_self (center n))

theorem local_le (hl : Lower n O) {G : AddSubgroup (Chain n X)}
    (hg : bounds n O W ≤ G) {S : ι → Set X} (ho : ∀ i, IsOpen (S i))
    (hs : ∀ i, S i ⊆ W) (hc : ∀ x ∈ W, ∃ i, x ∈ S i)
    (hh : ∀ i, cycles n O (S i) ≤ G) : cycles n O W ≤ G := by
  have hf (s : Finset ι) : cycles n O (⋃ i ∈ s, S i) ≤ G := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iUnion_false,iUnion_empty]
      intro a ha
      rw [inside_empty (mem_cycles.mp ha).1]
      exact G.zero_mem
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      apply union_le (ho i) (isOpen_biUnion fun j _ => ho j) hl _ (hh i) ih
      exact le_trans (bounds_mono (union_subset (hs i) (iUnion₂_subset fun j _ => hs j))) hg
  intro z hz
  obtain ⟨K,hK,hkw,hzK⟩ := compact_support (mem_cycles.mp hz).1
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover S ho (fun x hx => mem_iUnion.mpr (hc x (hkw hx)))
  exact hf s ⟨hzK.mono hs',hz.2⟩

theorem vanish_of_local (hl : Lower n O)
    (h : ∀ x, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ cycles n O V ≤ bounds n O V) : Vanish n O := by
  intro U hu
  choose S ho hx hs hh using fun x : U => h x.val U hu x.property
  exact local_le hl le_rfl ho hs (fun x h => ⟨⟨x,h⟩,hx _⟩)
    (fun i => le_trans (hh i) (bounds_mono (hs i)))

end TwoLink.External.Diag
