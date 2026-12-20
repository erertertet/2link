module

public import TwoLink.External.SingularSimplex

/-!
# The group law encoded by triangular horn fillers

Write R a b c for the assertion that a simplex exists with initial
faces a, b, c and every remaining face constant. The tetrahedral horn
conditions make R single-valued up to the relation R a b 0. We construct
the quotient group explicitly, including the criterion for a class to
vanish. Symmetry of R will follow from one extra simplicial dimension.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

structure Tri (S : Type) [Zero S] where
  R : S → S → S → Prop
  left (a : S) : R 0 a a
  right (a : S) : R a a 0
  sum (a c : S) : ∃ b, R a b c
  diff (b c : S) : ∃ a, R a b c
  horn₁ {a b c d e f : S} : R a b c → R b d f → R c e f → R a d e
  horn₂ {a b c d e f : S} : R a b c → R a d e → R c e f → R b d f
  horn₃ {a b c d e f : S} : R a b c → R a d e → R b d f → R c e f

namespace Tri

variable {S : Type} [Zero S] (T : Tri S)

def Symmetric : Prop := ∀ ⦃a b c⦄, T.R a b c → T.R c b a

def rel : Setoid S where
  r a b := T.R a b 0
  iseqv := {
    refl := T.right
    symm := fun {a _} h => T.horn₂ h (T.right a) (T.right 0)
    trans := fun h k => T.horn₁ h k (T.right 0) }

def G := Quotient T.rel

def cl (a : S) : T.G := Quotient.mk T.rel a

theorem cl_eq {a b : S} : T.cl a = T.cl b ↔ T.R a b 0 :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := T.rel) h⟩

def rep (u : T.G) : S := Quotient.out (u : Quotient T.rel)

theorem cl_rep (u : T.G) : T.cl (T.rep u) = u := Quotient.out_eq _

theorem transport {a b c a' b' c' : S} (h : T.R a b c)
    (ha : T.cl a = T.cl a') (hb : T.cl b = T.cl b') (hc : T.cl c = T.cl c') :
    T.R a' b' c' :=
  T.horn₁ (T.horn₂ (T.cl_eq.mp ha) h (T.left c)) (T.cl_eq.mp hb) (T.cl_eq.mp hc)

instance : Zero T.G := ⟨T.cl 0⟩

theorem cl_zero : T.cl 0 = 0 := rfl

theorem cl_eq_zero {a : S} : T.cl a = 0 ↔ T.R a 0 0 := T.cl_eq

instance : Add T.G :=
  ⟨fun u v => T.cl (T.sum (T.rep u) (T.rep v)).choose⟩

theorem sum_spec (a c : S) : T.R a (T.rep (T.cl a + T.cl c)) c :=
  T.transport (T.sum _ _).choose_spec (T.cl_rep _) (T.cl_rep _).symm (T.cl_rep _)

theorem relation {a b c : S} : T.R a b c ↔ T.cl a + T.cl c = T.cl b := by
  constructor
  · intro h
    rw [← T.cl_rep (T.cl a + T.cl c),T.cl_eq]
    exact T.horn₂ (T.sum_spec a c) h (T.right c)
  · intro he
    exact T.transport (T.sum_spec a c) rfl ((T.cl_rep _).trans he) rfl

instance : Neg T.G := ⟨fun u => T.cl (T.diff 0 (T.rep u)).choose⟩

theorem neg_add (u : T.G) : -u + u = 0 := by
  have h := T.relation.mp (T.diff 0 (T.rep u)).choose_spec
  rw [T.cl_rep] at h
  exact h

theorem assoc (u v w : T.G) : u + v + w = u + (v + w) := by
  have h := T.horn₁ (T.sum_spec (T.rep u) (T.rep v))
    (T.sum_spec _ (T.rep w)) (T.sum_spec (T.rep v) (T.rep w))
  have e := T.relation.mp h
  simp only [T.cl_rep] at e
  exact e.symm

theorem unit_left (u : T.G) : 0 + u = u := by
  have h := T.relation.mp (T.left (T.rep u))
  rw [T.cl_rep] at h
  exact h

theorem unit_right (u : T.G) : u + 0 = u := by
  have h := T.relation.mp (T.right (T.rep u))
  rw [T.cl_rep] at h
  exact h

theorem comm (hs : T.Symmetric) (u v : T.G) : u + v = v + u := by
  have h := T.relation.mp (hs (T.sum_spec (T.rep v) (T.rep u)))
  simp only [T.cl_rep] at h
  exact h

@[instance_reducible] def group (hs : T.Symmetric) : AddCommGroup T.G where
  add_assoc := T.assoc
  add_comm := T.comm hs
  zero_add := T.unit_left
  add_zero := T.unit_right
  neg_add_cancel := T.neg_add
  nsmul := nsmulRec
  zsmul := zsmulRec

end Tri
end TwoLink.External.HigherHur
