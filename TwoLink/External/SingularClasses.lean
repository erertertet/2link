module

public import TwoLink.External.SingularCompare
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Integral homology classes of explicit cycles

The quotient by the concrete boundary subgroup maps naturally to the
homology used in the ambient surgery argument. The cycles in degree
n+1 carry a surjective class map and the exact criterion for equality
of two classes.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open CategoryTheory Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

namespace Compare

variable (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)

lemma d_zero {i j : ℕ} (e : (ComplexShape.down ℕ).next i = j) (x : K.X i)
    (h : (K.d i j).hom x = 0) : (K.sc i).g.hom x = 0 := by
  subst j
  exact h

lemma p_eq {i j : ℕ} (e : (ComplexShape.down ℕ).prev j = i) (x y : K.X j) :
    (K.pOpcycles j).hom x = (K.pOpcycles j).hom y ↔
      ∃ z, (K.d i j).hom z = x - y := by
  subst i
  exact (K.sc j).moduleCat_pOpcycles_eq_iff x y

lemma cycle_zero (x : Cycles n X) :
    ((complex X).sc (n+1)).g.hom (toCat (n+1) X x.val) = 0 := by
  apply d_zero _ ((ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk _ n rfl))
  rw [← toCat_d,cycle_d,map_zero]

def cycle (n : ℕ) (X : Type) [TopologicalSpace X] :
    Cycles n X →+ (complex X).cycles (n+1) :=
  ((complex X).sc (n+1)).moduleCatCyclesIso.inv.hom.toAddMonoidHom.comp
    (((toCat (n+1) X).comp (Cycles n X).subtype).codRestrict
      ((complex X).sc (n+1)).g.hom.ker.toAddSubgroup (fun x => cycle_zero x))

lemma i_cycle (x : Cycles n X) :
    ((complex X).iCycles (n+1)).hom (cycle n X x) = toCat (n+1) X x.val :=
  ((complex X).sc (n+1)).moduleCatCyclesIso_inv_iCycles_apply
    ⟨toCat (n+1) X x.val,cycle_zero x⟩

lemma cycle_surjective (n : ℕ) (X : Type) [TopologicalSpace X] :
    Surjective (cycle n X) := by
  intro u
  obtain ⟨c,hc⟩ := (equiv (n+1) X).surjective (((complex X).iCycles (n+1)).hom u)
  change toCat (n+1) X c = _ at hc
  have h : d n c = 0 := by
    apply (equiv n X).injective
    rw [map_zero]
    change toCat n X _ = _
    rw [toCat_d,hc]
    exact congrArg (fun f : (complex X).cycles (n+1) ⟶ (complex X).X n => f.hom u)
      ((complex X).iCycles_d (n+1) n)
  refine ⟨⟨c,h⟩,?_⟩
  apply (ModuleCat.mono_iff_injective ((complex X).iCycles (n+1))).mp inferInstance
  exact (i_cycle _).trans hc

lemma cycle_push (f : C(X,Y)) (x : Cycles n X) :
    (HomologicalComplex.cyclesMap (map f) (n+1)).hom (cycle n X x) =
      cycle n Y (pushCycles n f x) := by
  apply (ModuleCat.mono_iff_injective ((complex Y).iCycles (n+1))).mp inferInstance
  refine (congrArg (fun u : (complex X).cycles (n+1) ⟶ (complex Y).X (n+1) =>
    u.hom (cycle n X x)) (HomologicalComplex.cyclesMap_i (map f) (n+1))).trans ?_
  change ((map f).f (n+1)).hom (((complex X).iCycles (n+1)).hom (cycle n X x)) =
    ((complex Y).iCycles (n+1)).hom _
  rw [i_cycle,i_cycle,pushCycles_val,toCat_push]

end Compare

open Compare

def classOf (n : ℕ) : Cycles n X →+ Ambient.H (n+1) X :=
  ((complex X).homologyπ (n+1)).hom.toAddMonoidHom.comp (cycle n X)

lemma classOf_surjective (n : ℕ) : Surjective (classOf (X := X) n) :=
  ((ModuleCat.epi_iff_surjective ((complex X).homologyπ (n+1))).mp inferInstance).comp
    (cycle_surjective n X)

lemma push_classOf (f : C(X,Y)) (x : Cycles n X) :
    Ambient.push (n+1) f (classOf n x) = classOf n (pushCycles n f x) := by
  refine (congrArg (fun u : (complex X).cycles (n+1) ⟶ (complex Y).homology (n+1) =>
    u.hom (cycle n X x)) (HomologicalComplex.homologyπ_naturality (Compare.map f) (n+1))).trans ?_
  change ((complex Y).homologyπ (n+1)).hom
    ((HomologicalComplex.cyclesMap (Compare.map f) (n+1)).hom _) = _
  rw [cycle_push]
  rfl

lemma i_classOf (x : Cycles n X) :
    ((complex X).homologyι (n+1)).hom (classOf n x) =
      ((complex X).pOpcycles (n+1)).hom (toCat (n+1) X x.val) := by
  rw [← i_cycle]
  exact congrArg (fun u : (complex X).cycles (n+1) ⟶ (complex X).opcycles (n+1) =>
    u.hom (cycle n X x)) (HomologicalComplex.homology_π_ι (n+1))

theorem class_eq_iff (x y : Cycles n X) :
    classOf n x = classOf n y ↔ ∃ z, d (n+1) z = x.val - y.val := by
  have inj : Injective ((complex X).homologyι (n+1)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine inj.eq_iff.symm.trans ?_
  rw [i_classOf,i_classOf,p_eq _ ((ComplexShape.down ℕ).prev_eq'
    (ComplexShape.down_mk (n+2) (n+1) rfl))]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,rfl⟩ := (equiv (n+2) X).surjective z
    refine ⟨v,(equiv (n+1) X).injective ?_⟩
    change toCat (n+1) X _ = toCat (n+1) X _
    rw [toCat_d,map_sub]
    exact h
  rintro ⟨v,h⟩
  exact ⟨toCat (n+2) X v,by rw [← toCat_d,h,map_sub]⟩

lemma class_zero_iff (x : Cycles n X) :
    classOf n x = 0 ↔ ∃ z, d (n+1) z = x.val := by
  simpa only [map_zero,AddSubgroup.coe_zero,sub_zero] using class_eq_iff x 0

@[simp] lemma class_boundary (z : Chain (n+2) X) : classOf n (boundary n z) = 0 :=
  (class_zero_iff _).mpr ⟨z,rfl⟩

variable {A : Type} [AddCommGroup A]

/-- Descent of any additive function on cycles that kills boundaries. -/
def desc (g : Cycles n X →+ A) (h : ∀ z, g (boundary n z) = 0) :
    Ambient.H (n+1) X →+ A :=
  (classOf n).liftOfSurjective (classOf_surjective n) ⟨g,by
    intro x hx
    obtain ⟨z,hz⟩ := (class_zero_iff x).mp hx
    have he : boundary n z = x := Subtype.ext hz
    exact (AddMonoidHom.mem_ker.mpr (he ▸ h z))⟩

@[simp] lemma desc_classOf (g : Cycles n X →+ A) (h : ∀ z, g (boundary n z) = 0)
    (x : Cycles n X) : desc g h (classOf n x) = g x := by
  simp [desc]

end TwoLink.Singular
