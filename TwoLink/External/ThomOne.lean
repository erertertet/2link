module

public import TwoLink.External.ThomDetect
public import TwoLink.External.HurEdges
public import TwoLink.External.Sphere

/-!
# Singular one-cocycles and periods

We identify the contribution of each oriented edge with the value of
an additive path transport. Vanishing of its periods is equivalent to
existence of a primitive, and can be checked using local path induction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular Set Hur
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y Z A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [AddCommGroup A] {n : ℕ} {U V O : Set Y} {b p q : Simplex 1 Y → A}
    {c : Chain 2 Y →+ A}

def pull (b : Simplex 1 Y → A) (f : C(X,Y)) : Simplex 1 X → A := fun e => b (f.comp e)

def diff (r : Y → A) (e : Simplex 1 Y) := r (e (.single 1)) - r (e (.single 0))

def ExactOn (b : Simplex 1 Y → A) (U : Set Y) (r : Y → A) : Prop :=
  ∀ e : Simplex 1 Y, range e ⊆ U → b e = diff r e

def OneOn (b : Simplex 1 Y → A) (U : Set Y) : Prop :=
  ∀ σ : Simplex 2 Y, range σ ⊆ U → δ b σ = 0

abbrev OneCocycle (b : Simplex 1 Y → A) := OneOn b univ

theorem face_range (σ : Simplex (n+1) Y) (i : Fin (n+2)) :
    range (face σ i) ⊆ range σ := range_comp_subset_range (incl i) σ

theorem δ_sub (a b : Simplex 1 Y → A) (σ : Simplex 2 Y) :
    δ (a - b) σ = δ a σ - δ b σ := by
  simp only [δ,Pi.sub_apply]
  abel

theorem δ_diff (r : Y → A) (σ : Simplex 2 Y) : δ (diff r) σ = 0 := by
  simp only [δ,diff,face_apply,incl_single]
  change r (σ (.single 2)) - r (σ (.single 1)) - (r (σ (.single 2)) - r (σ (.single 0))) +
    (r (σ (.single 1)) - r (σ (.single 0))) = 0
  abel

theorem δ_pull (b : Simplex 1 Y → A) (f : C(X,Y)) (σ : Simplex 2 X) :
    δ (pull b f) σ = δ b (f.comp σ) := rfl

theorem Primitive.change (hp : Primitive c U p) (r : Y → A) : Primitive c U (p - diff r) := by
  intro σ hσ
  rw [δ_sub,δ_diff,sub_zero,hp σ hσ]

theorem Primitive.sub (hp : Primitive c U p) (hq : Primitive c V q) :
    OneOn (p - q) (U ∩ V) := by
  intro σ hσ
  rw [δ_sub,← hp σ (hσ.trans inter_subset_left),← hq σ (hσ.trans inter_subset_right),sub_self]

theorem Primitive.restrict (hp : Primitive c U p) (hc : Vanish c O) :
    OneOn p (U ∩ O) := by
  intro σ hσ
  rw [← hp σ (hσ.trans inter_subset_left),hc σ (hσ.trans inter_subset_right)]

theorem Primitive.relative (hp : Primitive c U p) {r : Y → A} (hr : ExactOn p (U ∩ O) r) :
    Relative c O U :=
  ⟨_,hp.change r,fun e he => sub_eq_zero.mpr (hr e he)⟩

theorem OneOn.mono (hp : OneOn p U) (h : V ⊆ U) : OneOn p V :=
  fun σ hσ => hp σ (hσ.trans h)

theorem OneOn.comp (hp : OneOn p U) (f : C(X,Y)) (h : range f ⊆ U) :
    OneCocycle (pull p f) :=
  fun σ _ => hp (f.comp σ) ((range_comp_subset_range σ f).trans h)

def inc (U : Set Y) : C(U,Y) := ⟨Subtype.val,continuous_subtypeVal⟩

@[simp] theorem inc_range (U : Set Y) : range (inc U) = U := Subtype.range_coe

theorem OneOn.inc (hp : OneOn p U) : OneCocycle (pull p (Thom.inc U)) :=
  hp.comp _ (inc_range _).subset

theorem ExactOn.mono {r : Y → A} (hp : ExactOn p U r) (h : V ⊆ U) : ExactOn p V r :=
  fun e he => hp e (he.trans h)

theorem exact_on_iff (p : Simplex 1 Y → A) (U : Set Y) :
    (∃ r, ExactOn p U r) ↔ ∃ t, ∀ e, pull p (inc U) e = diff t e := by
  refine ⟨?_,?_⟩
  · rintro ⟨r,hr⟩
    exact ⟨r ∘ Subtype.val,fun e => hr ((inc U).comp e)
      ((range_comp_subset_range e (inc U)).trans (inc_range U).subset)⟩
  · rintro ⟨t,ht⟩
    let r : Y → A := Function.extend (Subtype.val : U → Y) t 0
    refine ⟨r,fun e he => ?_⟩
    obtain ⟨v,rfl⟩ := lift_map (f := inc U) Topology.IsEmbedding.subtypeVal e
      (he.trans (inc_range U).symm.subset)
    change pull p (inc U) v = r (v (.single 1)).val - r (v (.single 0)).val
    simp [ht,diff,r]

namespace OneCocycle

variable (hb : OneCocycle b) {x y z : Y}
include hb

theorem realize_eq {u : Path x y} {v : Path y z} {w : Path x z}
    (h : (u.trans v).Homotopic w) :
    b (edge w) = b (edge u) + b (edge v) := by
  obtain ⟨σ,hu,hv,hw⟩ := realize h
  have ht := hb σ (subset_univ _)
  rw [δ,hu,hv,hw] at ht
  rw [← sub_eq_zero]
  convert congrArg Neg.neg ht using 1 <;> abel

theorem trans (u : Path x y) (v : Path y z) :
    b (edge (u.trans v)) = b (edge u) + b (edge v) := hb.realize_eq (.refl _)

theorem refl (x : Y) : b (edge (Path.refl x)) = 0 := by
  have h := hb.trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem homotopic {u v : Path x y} (h : u.Homotopic v) : b (edge u) = b (edge v) := by
  have ht := hb.realize_eq ((Path.Homotopic.trans_refl u).trans h)
  rwa [hb.refl,add_zero,eq_comm] at ht

def val : Path.Homotopic.Quotient x y → A :=
  Quotient.lift (s := Path.Homotopic.setoid x y) (fun p => b (edge p))
    (fun _ _ h => hb.homotopic h)

theorem val_trans (u : Path.Homotopic.Quotient x y) (v : Path.Homotopic.Quotient y z) :
    hb.val (u.trans v) = hb.val u + hb.val v := by
  obtain ⟨u,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨v,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  exact hb.trans _ _

theorem potential [PathConnectedSpace Y] (x : Y)
    (h : ∀ p : Path x x, b (edge p) = 0) : ∃ t, ∀ e, b e = diff t e := by
  let s := PathConnectedSpace.somePath x
  refine ⟨fun y => b (edge (s y)),fun e => ?_⟩
  let q := (s (e (.single 1))).symm
  have l := h (((s (e (.single 0))).trans (along e)).trans q)
  have r := h ((s (e (.single 1))).trans q)
  rw [hb.trans,hb.trans,edge_along] at l
  rw [hb.trans] at r
  rw [diff,eq_sub_iff_add_eq]
  rw [add_comm (b e)]
  exact add_right_cancel (l.trans r.symm)

theorem exact_of_simple [SimplyConnectedSpace Y] : ∃ t, ∀ e, b e = diff t e := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact hb.potential x (fun p =>
    (hb.homotopic (SimplyConnectedSpace.paths_homotopic p (Path.refl x))).trans (hb.refl x))

end OneCocycle

end TwoLink.External.Thom
