module

public import TwoLink.External.SingularCut
public import TwoLink.Ambient.Torsion

/-!
# Exchanging the two sphere factors in a surgery

Use a single lift of the common boundary. The new meridian is the
old parallel after precomposing the lift with the transposition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cut

open Ambient (H₂)

variable {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
  {i : C(U,X)} {t : C(S × E,X)} {j : C(U,Y)} {s : C(S × E,Y)} {l : C(S × S,U)}

/-- The intersection condition for classes killed by the boundary inclusion. -/
def Isotropic (l : C(S × S,U)) (a b : S) (o : Orientation) : Prop :=
  ∀ d k : ℤ, d • Ambient.push 2 (parallel l b) (o 1) -
    k • Ambient.push 2 (meridian l a) (o 1) = 0 → 2*d*k = 0

/-- Assemble the algebraic cut with its actual maps and actual two sphere classes. -/
def swap (T : Tube i t) (T' : Tube j s)
    (hl : ∀ x, i (l x) = t (x.1,x.2.val)) (hs : ∀ x, j (l x) = s (x.2,x.1.val))
    (o : Orientation) (a b : S) (h : Isotropic l a b o) :
    Ambient.Surgery.Cut (Ambient.push 2 (core t) (o 1)) (H₂ U) (H₂ Y) where
  p := Ambient.push 2 i
  q := Ambient.push 2 j
  u := Ambient.push 2 (meridian l a) (o 1)
  v := Ambient.push 2 (parallel l b) (o 1)
  parallel := T.parallel_push hl o b
  old := T.surjective
  new := T'.surjective
  oldKernel := T.kernel hl o a
  newKernel := T'.kernel (l := l.comp .prodSwap) (fun x => hs x.swap) o b
  isotropic := h

end TwoLink.Singular.Cut
