module

public import TwoLink.External.SingularCap
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Integral representatives of homology functionals

For a homomorphism into a free abelian group, choose lifts of generators
of each leading-coordinate subgroup in a well-ordering of the basis.
Elimination of the largest coordinate yields a complement to the kernel.
This applies to the singular differential without any finiteness assumption.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cap

open Function Finsupp
open scoped Classical

section Splitting

variable {A ι : Type} [AddCommGroup A] [LinearOrder ι] (f : A →+ (ι →₀ ℤ))

private def upto (i : ι) : AddSubgroup A where
  carrier := {a | ∀ j, i < j → f a j = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy j hj := by rw [map_add,add_apply,hx j hj,hy j hj,add_zero]
  neg_mem' hx j hj := by rw [map_neg,neg_apply,hx j hj,neg_zero]

private lemma leading (i : ι) :
    ∃ a ∈ upto f i, (f a i = 0 → a = 0) ∧
      ∀ x ∈ upto f i, ∃ k : ℤ, k * f a i = f x i := by
  let p : A →+ ℤ := (FunLike.evalAddMonoidHom (ι →₀ ℤ) i).comp f
  let G := (upto f i).map p
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_zsmul_surjective (G:=G)
  obtain ⟨a,ha,e⟩ := AddSubgroup.mem_map.mp g.property
  have h (x : A) (hx : x ∈ upto f i) : ∃ k : ℤ, k * f a i = f x i := by
    obtain ⟨k,hk⟩ := hg ⟨p x,AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
    have hz := congrArg Subtype.val hk
    change k • g.val = p x at hz
    rw [← e,zsmul_eq_mul,Int.cast_id] at hz
    exact ⟨k,hz⟩
  by_cases he : f a i = 0
  · refine ⟨0,zero_mem _,fun _ => rfl,?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := h x hx
    rw [he,mul_zero] at hk
    exact ⟨0,by rw [zero_mul,hk]⟩
  exact ⟨a,ha,fun hh => (he hh).elim,h⟩

private lemma leading_independent (b : ι → A) (hb : ∀ i, b i ∈ upto f i)
    (hz : ∀ i, f (b i) i = 0 → b i = 0) (c : ι →₀ ℤ)
    (h : f (Finsupp.linearCombination ℤ b c) = 0) :
    Finsupp.linearCombination ℤ b c = 0 := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h ⊢
  generalize c.support = s at h ⊢
  induction s using Finset.induction_on_max with
  | empty => exact Finset.sum_empty
  | insert i s hi ih =>
    have hn : i ∉ s := fun h => lt_irrefl i (hi _ h)
    rw [Finset.sum_insert hn] at h ⊢
    let p : A →+ ℤ := (FunLike.evalAddMonoidHom (ι →₀ ℤ) i).comp f
    have ht : p (∑ j ∈ s, c j • b j) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [map_zsmul]
      change c j • f (b j) i = 0
      rw [hb j i (hi _ hj),smul_zero]
    have e : p (c i • b i + ∑ j ∈ s, c j • b j) = 0 := by
      change f _ i = 0
      rw [h,zero_apply]
    rw [map_add,ht,add_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] at e
    have hc : c i • b i = 0 := by
      rcases mul_eq_zero.mp e with h|h
      · rw [h,zero_smul]
      rw [hz _ h,smul_zero]
    rw [hc,zero_add] at h ⊢
    exact ih h

private lemma leading_span (hw : WellFounded ((· < ·) : ι → ι → Prop)) (b : ι → A)
    (hb : ∀ i, b i ∈ upto f i)
    (hs : ∀ i, ∀ x ∈ upto f i, ∃ k : ℤ, k * f (b i) i = f x i) (x : A) :
    ∃ c, f (Finsupp.linearCombination ℤ b c) = f x := by
  let P (x : A) := ∃ c, f (Finsupp.linearCombination ℤ b c) = f x
  have reduce (x : A) (h : ∀ i, x ∈ upto f i → f x i ≠ 0 → P x) : P x := by
    by_cases he : f x = 0
    · exact ⟨0,by rw [map_zero,map_zero,he]⟩
    have hm := support_nonempty_iff.mpr he
    apply h ((f x).support.max' hm)
    · intro j hj
      by_contra hn
      exact not_le.mpr hj ((f x).support.le_max' _ (mem_support_iff.mpr hn))
    exact mem_support_iff.mp ((f x).support.max'_mem hm)
  apply reduce
  intro i
  induction i using hw.induction generalizing x with
  | h i ih =>
    intro hx _
    obtain ⟨k,hk⟩ := hs i x hx
    let y := x - k • b i
    have h : P y := by
      apply reduce
      intro j hj hn
      apply ih j _ y hj hn
      by_contra! hji
      apply hn
      unfold y
      rw [map_sub,map_zsmul,sub_apply,smul_apply,zsmul_eq_mul,Int.cast_id]
      rcases hji.eq_or_lt with rfl|hlt
      · exact sub_eq_zero.mpr hk.symm
      rw [hx _ hlt,hb i _ hlt,mul_zero,sub_self]
    obtain ⟨c,hc⟩ := h
    exact ⟨c + Finsupp.single i k,by
      rw [map_add,linearCombination_single,map_add,hc]
      unfold y
      rw [map_sub,sub_add_cancel]⟩

end Splitting

theorem split_kernel {A ι : Type} [AddCommGroup A] (f : A →+ (ι →₀ ℤ)) :
    ∃ p : A →+ f.ker, ∀ a : f.ker, p a.val = a := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hw : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  choose b hb hz hs using leading f
  let T := Finsupp.linearCombination ℤ b
  have inj {c d} (h : f (T c) = f (T d)) : T c = T d := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply leading_independent f b hb hz
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr h
  choose t ht using leading_span f hw b hb hs
  let u : A →+ A := {
    toFun x := T (t x)
    map_zero' := inj (d:=0) (by rw [map_zero,ht,map_zero])
      |>.trans (map_zero T)
    map_add' x y := by
      rw [← map_add]
      apply inj
      rw [map_add,map_add]
      rw [ht,ht,ht,map_add] }
  have hu (x : A) : f (x - u x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (ht x).symm
  refine ⟨(AddMonoidHom.id A - u).codRestrict f.ker hu,?_⟩
  intro a
  have he : T (t a) = T 0 := inj (by
    rw [map_zero,map_zero]
    exact (ht a).trans (AddMonoidHom.mem_ker.mp a.property))
  apply Subtype.ext
  change a.val - T (t a) = _
  rw [he,map_zero,sub_zero]

variable {X : Type} [TopologicalSpace X]

/-- Every integral homology functional in degree two is represented by
an integral singular cocycle. -/
theorem representative (g : Ambient.H₂ X →+ ℤ) :
    ∃ u : Cocycle X, ∀ a x, Represents a x → u.eval a = g x := by
  obtain ⟨p,hp⟩ := split_kernel (d 1 (X := X))
  let q := (g.comp (classOf 1)).comp p
  have hq (a : Cycles 1 X) : q a.val = g (classOf 1 a) := by
    rw [show q a.val = g (classOf 1 (p a.val)) from rfl,hp]
  have hz (w : Chain 3 X) : q (d 2 w) = 0 :=
    (hq (boundary 1 w)).trans (by rw [class_boundary,map_zero])
  refine ⟨⟨q,hz⟩,?_⟩
  intro a x ha
  let z : Cycles 1 X := ⟨a,ha.cycle⟩
  exact (hq z).trans (congrArg g ((represents_class z).unique ha))

end TwoLink.Singular.Cap
