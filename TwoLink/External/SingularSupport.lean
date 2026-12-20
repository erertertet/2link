module

public import TwoLink.External.SingularSmall

/-!
# Chains in subspaces and covers by two sets

A chain in the ambient space comes from a subspace precisely when
each simplex with nonzero coefficient takes values in that subspace.
This gives the short exact sequence on small chains for a binary cover.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open scoped Classical
open Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} {U V : Set X} {a b : Chain n X}

theorem push_injective (n : ℕ) {f : C(X,Y)} (h : Injective f) : Injective (push n f) := by
  have eq : push n f = Finsupp.mapDomain.addMonoidHom (fun σ => f.comp σ) := by
    apply chain_ext
    intro σ
    rw [push_single,Finsupp.mapDomain.addMonoidHom_apply,single,single,Finsupp.mapDomain_single]
  rw [eq]
  exact Finsupp.mapDomain_injective fun _ _ he =>
    ContinuousMap.ext fun x => h (ContinuousMap.congr_fun he x)

def Inside (U : Set X) (c : Chain n X) : Prop :=
  On (fun σ => range σ ⊆ U) c

namespace Inside

lemma zero : Inside U (0 : Chain n X) := On.zero

lemma add (ha : Inside U a) (hb : Inside U b) : Inside U (a+b) := On.add ha hb

lemma sub (ha : Inside U a) (hb : Inside U b) : Inside U (a-b) := On.sub ha hb

lemma neg (ha : Inside U a) : Inside U (-a) := by simpa using (zero (U := U)).sub ha

lemma inter (hu : Inside U a) (hv : Inside V a) : Inside (U ∩ V) a :=
  fun σ hσ => subset_inter (hu σ hσ) (hv σ hσ)

lemma mono (ha : Inside U a) (h : U ⊆ V) : Inside V a :=
  fun σ hσ => (ha σ hσ).trans h

lemma boundary {c : Chain (n+1) X} (hc : Inside U c) : Inside U (d n c) := by
  apply On.map
  intro σ hσ
  rw [d_single]
  apply On.sum
  intro j _
  apply On.smul
  exact On.single_of (by rintro _ ⟨x,rfl⟩; exact hc _ hσ ⟨incl j x,rfl⟩)

lemma included (c : Chain n U) : Inside U (push n (.subtypeVal U) c) :=
  On.push_of _ fun σ _ _ he => by obtain ⟨x,rfl⟩ := he; exact (σ x).property

lemma lift (ha : Inside U a) : ∃ c : Chain n U, push n (.subtypeVal U) c = a := by
  have hs (σ : Simplex n X) (hσ : σ ∈ a.support) :
      single σ ∈ (push n (.subtypeVal U)).range := by
    let t : Simplex n U := ⟨fun x => ⟨σ x,ha σ hσ ⟨x,rfl⟩⟩,σ.continuous.subtype_mk _⟩
    exact ⟨single t,(push_single _ t).trans rfl⟩
  change a ∈ (push n (.subtypeVal U)).range
  rw [chain_sum a]
  exact sum_mem fun σ hσ => AddSubgroup.zsmul_mem _ (hs _ hσ) _

lemma iff : Inside U a ↔ ∃ c : Chain n U, push n (.subtypeVal U) c = a :=
  ⟨lift,by rintro ⟨c,rfl⟩; exact included c⟩

end Inside

structure Cover (X : Type) [TopologicalSpace X] where
  U : Set X
  V : Set X
  ou : IsOpen U
  ov : IsOpen V
  cover : ∀ x, x ∈ U ∨ x ∈ V

namespace Cover

variable (C : Cover X)

def pieces : Bool → Set X
  | false => C.U
  | true => C.V

lemma isOpen (i : Bool) : IsOpen (C.pieces i) := by cases i; exact C.ou; exact C.ov

lemma covered (x : X) : ∃ i, x ∈ C.pieces i :=
  (C.cover x).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

lemma small (ha : Inside C.U a) (hb : Inside C.V b) : Small C.pieces (a+b) :=
  Small.add (fun σ h => ⟨false,ha σ h⟩) (fun σ h => ⟨true,hb σ h⟩)

theorem split (ha : Small C.pieces a) : ∃ x y, Inside C.U x ∧ Inside C.V y ∧ a = x+y := by
  let P (σ : Simplex n X) := range σ ⊆ C.U
  let x := a.filter P
  refine ⟨x,a-x,?_,?_,(add_sub_cancel _ _).symm⟩
  · intro σ h
    unfold x at h
    rw [Finsupp.support_filter] at h
    exact (Finset.mem_filter.mp h).2
  intro σ h
  have he := Finsupp.mem_support_iff.mp h
  unfold x at he
  rw [sub_apply,Finsupp.filter_apply] at he
  by_cases hu : P σ
  · simp [hu] at he
  rw [ite_eq_right hu,sub_zero] at he
  obtain ⟨i,hi⟩ := ha σ (Finsupp.mem_support_iff.mpr he)
  cases i
  · exact (hu hi).elim
  exact hi

abbrev W := C.U ∩ C.V

def left : C(C.W,C.U) := ContinuousMap.inclusion inter_subset_left

def right : C(C.W,C.V) := ContinuousMap.inclusion inter_subset_right

lemma left_push (z : Chain n C.W) :
    push n (.subtypeVal C.U) (push n C.left z) = push n (.subtypeVal C.W) z := by
  rw [← push_comp]
  rfl

lemma right_push (z : Chain n C.W) :
    push n (.subtypeVal C.V) (push n C.right z) = push n (.subtypeVal C.W) z := by
  rw [← push_comp]
  rfl

end Cover

end TwoLink.Singular
