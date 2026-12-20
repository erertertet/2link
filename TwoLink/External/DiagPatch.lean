module

public import TwoLink.External.DiagSplit
public import TwoLink.External.ThomDetect
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Patching relative functionals on two open sets

A relative functional is represented on ambient chains and constrained
only on relative cycles. To patch, subdivide a putative relation between
the two functionals and split its filling into the two open sets. The
remaining common cycle is supported in the overlap, modulo chains in O.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set

variable {X : Type} [TopologicalSpace X] {n : ℕ}
    {O U V W : Set X} {a b : Chain n X}

abbrev Weight (n : ℕ) (X : Type) [TopologicalSpace X] := Chain n X →+ ℚ

def Valid (O U : Set X) (f : Weight n X) : Prop := bounds n O U ≤ f.ker

def Agrees (O U : Set X) (f g : Weight n X) : Prop :=
  ∀ z ∈ cycles n O U, f z = g z

variable {f g r : Weight n X}

lemma valid_zero : Valid O U (0 : Weight n X) := fun _ _ => rfl

lemma Valid.mono (hf : Valid O U f) (h : V ⊆ U) : Valid O V f :=
  le_trans (bounds_mono h) hf

lemma Agrees.mono (h : Agrees O U f g) (k : V ⊆ U) : Agrees O V f g :=
  fun _ hz => h _ (cycles_mono k hz)

lemma Agrees.symm (h : Agrees O U f g) : Agrees O U g f :=
  fun _ hz => (h _ hz).symm

lemma Agrees.trans (h : Agrees O U f g) (k : Agrees O U g r) : Agrees O U f r :=
  fun _ hz => (h _ hz).trans (k _ hz)

lemma Agrees.refl : Agrees O U f f := fun _ _ => rfl

lemma Valid.off (hf : Valid O U f) (ha : Inside U a) (ho : Inside O a) : f a = 0 :=
  hf (bounds_off ha ho)

lemma Valid.boundary (hf : Valid O U f) {z : Chain (n+1) X} (hz : Inside U z) :
    f (d n z) = 0 := hf (bounds_d hz)

lemma Valid.iter (hf : Valid O U f) (ha : a ∈ cycles n O U) (t : ℕ) :
    f (Singular.iter n t a) = f a := by
  have h : f (a - Singular.iter n t a) = 0 := hf (class_iter ha t)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem agree_union (hl : Lower n O) (hu : IsOpen U) (hv : IsOpen V)
    (hf : Valid O (U ∪ V) f) (hg : Valid O (U ∪ V) g)
    (ha : Agrees O U f g) (hb : Agrees O V f g) : Agrees O (U ∪ V) f g := by
  have he : cycles n O (U ∪ V) ≤ (f - g).ker := by
    apply union_le hu hv hl
    · intro z hz
      exact sub_eq_zero.mpr ((show f z = 0 from hf hz).trans (show g z = 0 from hg hz).symm)
    · intro z hz
      exact sub_eq_zero.mpr (ha z hz)
    · intro z hz
      exact sub_eq_zero.mpr (hb z hz)
  exact fun z hz => sub_eq_zero.mp (he hz)

theorem overlap_cancel (hf : Valid O U f) (hg : Valid O V g)
    (he : Agrees O (U ∩ V) f g) (ha : a ∈ cycles n O U) (hb : b ∈ cycles n O V)
    (hs : Inside O (a+b)) : f a + g b = 0 := by
  obtain ⟨z,hz,h₁,h₂⟩ := isolate (mem_cycles.mp ha).1 (mem_cycles.mp hb).1 hs
  have hzr : z ∈ relative O n := by
    rw [← sub_sub_cancel a z]
    exact (relative O n).sub_mem ha.2 (supported_relative h₁)
  have h := hf.off ((mem_cycles.mp ha).1.sub (hz.mono inter_subset_left)) h₁
  have k := hg.off ((mem_cycles.mp hb).1.add (hz.mono inter_subset_right)) h₂
  rw [map_sub,sub_eq_zero,he z ⟨hz,hzr⟩] at h
  rw [map_add] at k
  rw [h,add_comm,k]

theorem cancel (hu : IsOpen U) (hv : IsOpen V) (hf : Valid O U f) (hg : Valid O V g)
    (he : Agrees O (U ∩ V) f g) (ha : a ∈ cycles n O U) (hb : b ∈ cycles n O V)
    (hs : a+b ∈ bounds n O (U ∪ V)) : f a + g b = 0 := by
  obtain ⟨_,w,hw,hz⟩ := mem_bounds.mp hs
  obtain ⟨t,p,q,hp,hq,hpq⟩ := (split_small hu hv hw).exists
  have hs := iter_inside hz t
  rw [map_sub,map_add,← d_iter,hpq,map_add,show iter n t a + iter n t b -
    (d n p + d n q) = (iter n t a - d n p) + (iter n t b - d n q) by abel] at hs
  have h := overlap_cancel hf hg he
    ((cycles n O U).sub_mem (subdiv_cycle ha t) (d_cycle hp))
    ((cycles n O V).sub_mem (subdiv_cycle hb t) (d_cycle hq)) hs
  rwa [map_sub,map_sub,hf.boundary hp,hg.boundary hq,sub_zero,sub_zero,hf.iter ha,hg.iter hb] at h

theorem extend_rat {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (q : A →+ ℚ) (h : ∀ x, i x = 0 → q x = 0) :
    ∃ g : B →+ ℚ, ∀ x, g (i x) = q x := by
  have : CategoryTheory.Injective (ModuleCat.of ℤ ℚ) :=
    (Module.injective_iff_injective_object ℤ ℚ).mp (Module.Baer.of_isDivisibleBy ℚ).injective
  exact Thom.factor (J := ModuleCat.of ℤ ℚ) i q h

theorem patch (hu : IsOpen U) (hv : IsOpen V) (hf : Valid O U f) (hg : Valid O V g)
    (he : Agrees O (U ∩ V) f g) :
    ∃ r, Valid O (U ∪ V) r ∧ Agrees O U r f ∧ Agrees O V r g := by
  let A := cycles n O U
  let B := cycles n O V
  let C := bounds n O (U ∪ V)
  let i := (A.subtype.coprod B.subtype).coprod C.subtype
  let q := ((f.comp A.subtype).coprod (g.comp B.subtype)).coprod (0 : C →+ ℚ)
  have hc : ∀ x, i x = 0 → q x = 0 := by
    rintro ⟨⟨a,b⟩,c⟩ h
    change a.val + b.val + c.val = 0 at h
    change f a.val + g b.val + 0 = 0
    rw [add_zero]
    apply cancel hu hv hf hg he a.property b.property
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem c.property
  obtain ⟨r,hr⟩ := extend_rat i q hc
  refine ⟨r,?_,?_,?_⟩
  · intro z hz
    change r z = 0
    simpa [i,q] using hr ((0,0),⟨z,hz⟩)
  · intro z hz
    simpa [i,q] using hr ((⟨z,hz⟩,0),0)
  · intro z hz
    simpa [i,q] using hr ((0,⟨z,hz⟩),0)

end TwoLink.External.Diag
