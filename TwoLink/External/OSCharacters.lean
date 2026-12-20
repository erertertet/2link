module

public import TwoLink.External.OSTower
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Integral characters of an RFRS chain

For finitely generated groups, a finite list of integral characters
detects the rational abelianization. The common kernels for successive
finite index subgroups form a normal refinement of the RFRS chain.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Ordered Function

variable {G : Type} [Group G]

theorem characters (G : Type) [Group G] [Group.FG G] :
    ∃ L : List (Character G), ∀ g : G, (∀ f ∈ L, f g = 1) →
      ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈ commutator G := by
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of G)
  let T := Submodule.torsion ℤ (Additive (Group.Abelianization G))
  let B := Module.finBasis ℤ ((Additive (Group.Abelianization G)) ⧸ T)
  let f (i : Fin _) : Character G :=
    (AddMonoidHom.toMultiplicative ((B.coord i).comp T.mkQ).toAddMonoidHom).comp
      Group.Abelianization.of
  refine ⟨List.ofFn f,fun g hg => ?_⟩
  have he : T.mkQ (Additive.ofMul (Group.Abelianization.of g)) = 0 := by
    apply B.ext_elem
    intro i
    rw [map_zero,zero_apply]
    exact hg _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨z,hz⟩ := (Submodule.mem_torsion_iff _).mp he
  change (z : ℤ) • Additive.ofMul (Group.Abelianization.of g) = 0 at hz
  rw [← ofMul_zpow] at hz
  have fin := isOfFinOrder_iff_zpow_eq_one.mpr
    (show ∃ n : ℤ, n ≠ 0 ∧ Group.Abelianization.of g ^ n = 1 from
      ⟨z.val,nonZeroDivisors.ne_zero z.property,congrArg Additive.toMul hz⟩)
  obtain ⟨k,hk,e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  refine ⟨k,hk.ne',?_⟩
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  exact e

lemma char_kills (f : Character G) {g : G} {k : ℕ} (hk : k ≠ 0)
    (hg : g^k ∈ commutator G) : f g = 1 := by
  have h : f (g^k) = 1 := Group.Abelianization.commutator_le_ker f hg
  rwa [map_pow,pow_eq_one_iff_left hk] at h

def ann (H : Subgroup G) : Subgroup G :=
  (⨅ f : Character H, f.ker).map H.subtype

lemma ann_le (H : Subgroup G) : ann H ≤ H := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

lemma mem_ann {H : Subgroup G} (g : H) : (g : G) ∈ ann H ↔ ∀ f : Character H, f g = 1 := by
  unfold ann
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x,hx,h⟩
    have he : x = g := Subtype.ext h
    subst x
    exact Subgroup.mem_iInf.mp hx
  exact fun h => ⟨g,Subgroup.mem_iInf.mpr h,rfl⟩

lemma ann_mono {H U : Subgroup G} (h : H ≤ U) : ann H ≤ ann U := by
  intro g hg
  let x : H := ⟨g,ann_le H hg⟩
  exact (mem_ann (Subgroup.inclusion h x)).mpr fun f =>
    (mem_ann x).mp hg (f.comp (Subgroup.inclusion h))

instance ann_normal (H : Subgroup G) [H.Normal] : (ann H).Normal where
  conj_mem g hg x := by
    let a : H := ⟨g,ann_le H hg⟩
    exact (mem_ann (MulAut.conjNormal x a)).mpr fun f =>
      (mem_ann a).mp hg (f.comp (MulAut.conjNormal x).toMonoidHom)

def refineGroup (A : RFRS G) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => ann (A.H i)

instance refine_normal (A : RFRS G) (i : ℕ) : (refineGroup A i).Normal := by
  cases i <;> rw [refineGroup] <;> infer_instance

lemma refine_down (A : RFRS G) (i : ℕ) : refineGroup A (i+1) ≤ refineGroup A i := by
  cases i with
  | zero => exact le_top
  | succ n => exact ann_mono (A.down n)

lemma refine_sub [Group.FG G] (A : RFRS G) (i : ℕ) : refineGroup A i ≤ A.H i := by
  cases i with
  | zero => rw [A.start]; exact le_top
  | succ i =>
    intro g hg
    let x : A.H i := ⟨g,ann_le _ hg⟩
    obtain ⟨L,hl⟩ := characters (A.H i)
    obtain ⟨k,hk,h⟩ := hl x (fun f _ => (mem_ann x).mp hg f)
    exact A.rational i x k hk h

end TwoLink.Algebra.Published.OS
