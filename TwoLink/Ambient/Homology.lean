module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Integral homology and induced maps

All homology groups of spaces in the geometric statements use mathlib's
singular homology functor. The induced map of a continuous map is functorial
and invariant under homotopy, including on unpointed spaces.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open AlgebraicTopology CategoryTheory

abbrev intHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((intHomology n).obj (TopCat.of X) : Type)

abbrev H₂ (X : Type) [TopologicalSpace X] := H 2 X

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def push (n : ℕ) (f : C(X,Y)) : H n X →+ H n Y :=
  ((intHomology n).map (TopCat.ofHom f)).hom.toAddMonoidHom

theorem push_comp (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (x : H n X) :
    push n (g.comp f) x = push n g (push n f x) := by
  have he := (intHomology n).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg (fun u : (intHomology n).obj (TopCat.of X) ⟶ (intHomology n).obj (TopCat.of Z) =>
    u.hom x) he

theorem push_id (n : ℕ) (x : H n X) : push n (ContinuousMap.id X) x = x := by
  exact congrArg (fun u : (intHomology n).obj (TopCat.of X) ⟶ (intHomology n).obj (TopCat.of X) =>
    u.hom x) ((intHomology n).map_id (TopCat.of X))

theorem push_homotopy (n : ℕ) {f g : C(X,Y)} (K : ContinuousMap.Homotopy f g) :
    push n f = push n g := by
  let T : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := K
  have he : (intHomology n).map (TopCat.ofHom f) = (intHomology n).map (TopCat.ofHom g) :=
    T.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
  exact congrArg (fun u : (intHomology n).obj (TopCat.of X) ⟶ (intHomology n).obj (TopCat.of Y) =>
    u.hom.toAddMonoidHom) he

theorem push_split (n : ℕ) (s : C(X,Y)) (r : C(Y,X)) (h : ∀ x, r (s x) = x)
    (x : H n X) : push n r (push n s x) = x := by
  rw [← push_comp, show r.comp s = ContinuousMap.id X from ContinuousMap.ext h, push_id]

end TwoLink.Ambient
