module

public import TwoLink.External.SingularClasses

/-!
# Chain representatives including degree zero

Use the injection of homology into chains modulo boundaries to describe
representatives uniformly in every degree. The only special feature of
degree zero is that every chain represents a class.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open CategoryTheory Function Compare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {a b : Chain n X} {x y : Ambient.H n X}

def embed (n : ℕ) : Ambient.H n X →+ (complex X).opcycles n :=
  ((complex X).homologyι n).hom.toAddMonoidHom

def project (n : ℕ) : Chain n X →+ (complex X).opcycles n :=
  ((complex X).pOpcycles n).hom.toAddMonoidHom.comp (toCat n X)

def Represents (a : Chain n X) (x : Ambient.H n X) : Prop :=
  embed n x = project n a

lemma embed_injective (n : ℕ) : Injective (embed n (X := X)) :=
  (ModuleCat.mono_iff_injective ((complex X).homologyι n)).mp inferInstance

lemma project_eq (a b : Chain n X) :
    project n a = project n b ↔ ∃ z, d n z = a-b := by
  change ((complex X).pOpcycles n).hom (toCat n X a) =
    ((complex X).pOpcycles n).hom (toCat n X b) ↔ _
  rw [p_eq _ ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk (n+1) n rfl))]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,rfl⟩ := (equiv (n+1) X).surjective z
    refine ⟨v,(equiv n X).injective ?_⟩
    change toCat n X _ = toCat n X _
    rw [toCat_d,map_sub]
    exact h
  rintro ⟨v,h⟩
  exact ⟨toCat (n+1) X v,by rw [← toCat_d,h,map_sub]⟩

lemma represented (x : Ambient.H n X) : ∃ a, Represents a x := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((complex X).pOpcycles n)).mp
    inferInstance (embed n x)
  obtain ⟨v,rfl⟩ := (equiv n X).surjective z
  exact ⟨v,hz.symm⟩

lemma represents_class (x : Cycles n X) : Represents x.val (classOf n x) := i_classOf x

namespace Represents

lemma unique (ha : Represents a x) (hb : Represents a y) : x = y :=
  embed_injective n (Eq.trans ha (Eq.symm hb))

lemma zero : Represents (0 : Chain n X) 0 := (map_zero _).trans (map_zero _).symm

lemma add (ha : Represents a x) (hb : Represents b y) : Represents (a+b) (x+y) := by
  unfold Represents at *
  rw [map_add,map_add,ha,hb]

lemma neg (ha : Represents a x) : Represents (-a) (-x) := by
  unfold Represents at *
  rw [map_neg,map_neg,ha]

lemma sub (ha : Represents a x) (hb : Represents b y) : Represents (a-b) (x-y) := by
  unfold Represents at *
  rw [map_sub,map_sub,ha,hb]

lemma eq_iff (ha : Represents a x) (hb : Represents b y) :
    x = y ↔ ∃ z, d n z = a-b := by
  unfold Represents at *
  rw [← (embed_injective n).eq_iff,ha,hb,project_eq]

lemma zero_iff (ha : Represents a x) : x = 0 ↔ ∃ z, d n z = a := by
  simpa only [sub_zero] using ha.eq_iff zero

lemma push (ha : Represents a x) (f : C(X,Y)) :
    Represents (Singular.push n f a) (Ambient.push n f x) := by
  refine (congrArg (fun u : (complex X).homology n ⟶ (complex Y).opcycles n =>
    u.hom x) (HomologicalComplex.homologyι_naturality (Compare.map f) n)).trans ?_
  change (HomologicalComplex.opcyclesMap (Compare.map f) n).hom (embed n x) =
    ((complex Y).pOpcycles n).hom (toCat n Y _)
  rw [show embed n x = _ from ha,toCat_push]
  exact congrArg (fun u : (complex X).X n ⟶ (complex Y).opcycles n =>
    u.hom (toCat n X a)) (HomologicalComplex.p_opcyclesMap (Compare.map f) n)

lemma cycle {a : Chain (n+1) X} {x : Ambient.H (n+1) X} (ha : Represents a x) :
    d n a = 0 := by
  obtain ⟨z,rfl⟩ := classOf_surjective n x
  obtain ⟨b,hb⟩ := (ha.eq_iff (represents_class z)).mp rfl
  have h := d_d b
  rwa [hb,map_sub,cycle_d,sub_zero] at h

end Represents

lemma represents_boundary (z : Chain (n+1) X) : Represents (d n z) 0 := by
  unfold Represents
  rw [map_zero]
  symm
  rw [← map_zero (project n (X := X)),project_eq,sub_zero]
  exact ⟨z,rfl⟩

def classZero : Chain 0 X →+ Ambient.H 0 X :=
  (complex X).isoHomologyι₀.inv.hom.toAddMonoidHom.comp (project 0)

lemma represents_zero_dim (a : Chain 0 X) : Represents a (classZero a) :=
  congrArg (fun u : (complex X).opcycles 0 ⟶ (complex X).opcycles 0 =>
    u.hom (project 0 a)) (complex X).isoHomologyι₀.inv_hom_id

lemma classZero_surjective : Surjective (classZero (X := X)) := by
  intro x
  obtain ⟨a,ha⟩ := represented x
  exact ⟨a,(represents_zero_dim a).unique ha⟩

lemma push_classZero (f : C(X,Y)) (a : Chain 0 X) :
    Ambient.push 0 f (classZero a) = classZero (push 0 f a) :=
  ((represents_zero_dim a).push f).unique (represents_zero_dim _)

end TwoLink.Singular
