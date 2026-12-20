module

public import TwoLink.External.SingularLocalMV

/-!
# Assembling relative classes over compact sets

For supports in degree n, vanishing above n implies that a class is
determined by its images at points. Conversely, a family of point
classes admitting representatives locally has one representative chain
on an entire compact set.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Local

open Set External.Diag
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {K L : Set X} {a b : Chain n X}

def Upper (n : ℕ) (K : Set X) : Prop :=
  ∀ m > n, Cyc m K ≤ Bdy m K

lemma bdy_empty (a : Chain n X) : a ∈ Bdy n ∅ := by
  apply bdy_off
  rw [compl_empty]
  exact whole _

lemma upper_empty (n : ℕ) : Upper n (∅ : Set X) := fun _ _ a _ => bdy_empty a

lemma Upper.union (ha : Upper n K) (hb : Upper n L) (hk : IsClosed K) (hl : IsClosed L)
    (hc : Upper n (K ∩ L)) : Upper n (K ∪ L) := by
  intro m hm a h
  exact bdy_union hk hl (hc _ (Nat.lt_succ_of_lt hm))
    (ha m hm (cyc_mono subset_union_left h)) (hb m hm (cyc_mono subset_union_right h))

variable [T2Space X]

/-- Compact induction using closed pieces. Each piece may first be replaced
by an arbitrary compact subset of itself before the two pieces are combined. -/
theorem compact_induction (hk : IsCompact K) (P : Set X → Prop) (he : P ∅)
    (hu : ∀ A B, A ⊆ K → B ⊆ K → IsCompact A → IsCompact B → P A → P B → P (A ∪ B))
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ L, L ⊆ K → L ⊆ U → IsCompact L → P L) : P K := by
  let Q (S : Set X) := ∃ A, S ⊆ A ∧ A ⊆ K ∧ IsCompact A ∧ ∀ L, L ⊆ A → IsCompact L → P L
  suffices Q K by
    obtain ⟨A,ka,_,_,h⟩ := this
    exact h K ka hk
  apply hk.induction_on (p := Q)
  · refine ⟨∅,Subset.rfl,empty_subset K,isCompact_empty,?_⟩
    intro L h _
    rwa [eq_empty_of_subset_empty h]
  · rintro S T st ⟨A,ta,h⟩
    exact ⟨A,st.trans ta,h⟩
  · rintro S T ⟨A,sa,ak,ha,pa⟩ ⟨B,tb,bk,hb,pb⟩
    refine ⟨A ∪ B,union_subset_union sa tb,union_subset ak bk,ha.union hb,?_⟩
    intro L lab h
    have h₁ := h.inter_right ha.isClosed
    have h₂ := h.inter_right hb.isClosed
    have e : (L ∩ A) ∪ (L ∩ B) = L := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left lab]
    rw [← e]
    exact hu _ _ (inter_subset_right.trans ak) (inter_subset_right.trans bk)
      h₁ h₂ (pa _ inter_subset_right h₁) (pb _ inter_subset_right h₂)
  intro x hx
  obtain ⟨U,hU,p⟩ := hl x hx
  obtain ⟨V,vu,hv,hxv⟩ := mem_nhds_iff.mp hU
  obtain ⟨S,R,hs,hr,hsr,hxr,hd⟩ := (hk.diff hv).separation_of_notMem
    (show x ∉ K \ V from fun h => h.2 hxv)
  have hs' : K \ S ⊆ V := fun _ h => by_contra fun hn => h.2 (hsr ⟨h.1,hn⟩)
  refine ⟨K ∩ R,inter_mem_nhdsWithin K (hr.mem_nhds hxr),K \ S,
    fun _ h => ⟨h.1,disjoint_left.mp hd.symm h.2⟩,sdiff_subset,hk.diff hs,?_⟩
  exact fun L h => p L (h.trans sdiff_subset) (h.trans (hs'.trans vu))

/-- The same boundary witness works on a neighborhood because its error
term has compact support disjoint from the closed support of the class. -/
lemma bdy_neighborhood (h : a ∈ Bdy n K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ a ∈ Bdy n U := by
  obtain ⟨w,hw⟩ := bdy_iff.mp h
  obtain ⟨L,hl,e,hs⟩ := compact_support hw
  refine ⟨Lᶜ,hl.isClosed.isOpen_compl,fun _ hx hy => e hy hx,bdy_iff.mpr ⟨w,?_⟩⟩
  rwa [compl_compl]

lemma cyc_neighborhood (h : a ∈ Cyc n K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ a ∈ Cyc n U := by
  cases n with
  | zero => exact ⟨univ,isOpen_univ,subset_univ _,by trivial⟩
  | succ n =>
    obtain ⟨L,hl,e,hs⟩ := compact_support (mem_relative.mp h)
    refine ⟨Lᶜ,hl.isClosed.isOpen_compl,fun _ hx hy => e hy hx,mem_relative.mpr ?_⟩
    rwa [compl_compl]

theorem bdy_of_points (hk : IsCompact K)
    (hv : ∀ L, L ⊆ K → IsCompact L → Cyc (n+1) L ≤ Bdy (n+1) L)
    (hp : ∀ x ∈ K, a ∈ Bdy n {x}) : a ∈ Bdy n K := by
  apply compact_induction hk (fun L => a ∈ Bdy n L) (bdy_empty _)
  · intro A B ak _ ha hb
    exact bdy_union ha.isClosed hb.isClosed (hv _ (inter_subset_left.trans ak)
      (ha.inter_right hb.isClosed))
  intro x hx
  obtain ⟨U,hu,hx',h⟩ := bdy_neighborhood (hp x hx)
  exact ⟨U,hu.mem_nhds (hx' (mem_singleton x)),fun _ _ e _ => bdy_mono e h⟩

def Realizes (K : Set X) (f : X → Chain n X) : Prop :=
  ∃ a, a ∈ Cyc n K ∧ ∀ x ∈ K, a - f x ∈ Bdy n {x}

theorem patch (hk : IsCompact K)
    (hv : ∀ L, L ⊆ K → IsCompact L → Cyc (n+1) L ≤ Bdy (n+1) L)
    (f : X → Chain n X) (hf : ∀ x ∈ K, ∃ U ∈ 𝓝 x, Realizes (K ∩ U) f) :
    Realizes K f := by
  apply compact_induction hk (fun L => Realizes L f) ⟨0,zero_mem _,fun _ hx => hx.elim⟩
  · rintro A B ak _ ha hb ⟨a,hca,hpa⟩ ⟨b,hcb,hpb⟩
    have he : a-b ∈ Bdy n (A ∩ B) := by
      apply bdy_of_points (ha.inter_right hb.isClosed)
        (fun L h => hv L ((h.trans inter_subset_left).trans ak))
      intro x hx
      rw [← sub_sub_sub_cancel_right a b (f x)]
      exact (Bdy n _).sub_mem (hpa x hx.1) (hpb x hx.2)
    obtain ⟨c,hc,u,v⟩ := glue ha.isClosed hb.isClosed hca hcb he
    refine ⟨c,hc,?_⟩
    rintro x (hx|hx)
    · rw [show c - f x = (a - f x) - (a - c) by abel]
      exact (Bdy n _).sub_mem (hpa x hx) (bdy_mono (singleton_subset_iff.mpr hx) u)
    rw [show c - f x = (b - f x) - (b - c) by abel]
    exact (Bdy n _).sub_mem (hpb x hx) (bdy_mono (singleton_subset_iff.mpr hx) v)
  intro x hx
  obtain ⟨U,hu,a,ha,he⟩ := hf x hx
  exact ⟨U,hu,fun L lk lu _ => ⟨a,cyc_mono (subset_inter lk lu) ha,
    fun y h => he y ⟨lk h,lu h⟩⟩⟩

end TwoLink.Singular.Local
