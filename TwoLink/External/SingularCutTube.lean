module

public import TwoLink.External.SingularCutOpen
public import TwoLink.External.SingularCutProduct

/-!
# The open cover of a tubular sphere and its exterior

The actual overlap of a product tube with the exterior of its core
is the punctured tube. Radial coordinates identify the inclusion of
the unit normal spheres with a homotopy equivalence onto that overlap.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cut

open Topology Set Function Product

abbrev S := Sphere 2
abbrev E := SphereCharts.Space 3
abbrev Punctured := ↥({0}ᶜ : Set E)

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]

def core (t : C(S × E,X)) : C(S,X) := t.comp (horizontal 0)

def rim : C(S × S, S × E) := (ContinuousMap.id _).prodMap (.subtypeVal _)

def punctured : C(S × Punctured,S × E) := (ContinuousMap.id _).prodMap (.subtypeVal _)

def meridian (l : C(S × S,U)) (a : S) : C(S,U) := l.comp (vertical a)

def parallel (l : C(S × S,U)) (b : S) : C(S,U) := l.comp (horizontal b)

def radial : ContinuousMap.HomotopyEquiv S Punctured :=
  let R := Set.Ioi (0:ℝ)
  have : ContractibleSpace R :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  (product_inclusion S (⟨1,zero_lt_one⟩ : R)).trans
    (homeomorphUnitSphereProd E).symm.toHomotopyEquiv

lemma radial_apply (b : S) : (radial.toFun b).val = b.val :=
  (homeomorphUnitSphereProd_symm_apply_coe E (b,⟨1,zero_lt_one⟩)).trans (one_smul _ _)

/-- An exterior and product tube of one core sphere. -/
structure Tube (i : C(U,X)) (t : C(S × E,X)) : Prop where
  exterior : IsOpenEmbedding i
  tube : IsOpenEmbedding t
  outside : range i = (range (fun a : S => t (a,0)))ᶜ

variable {i : C(U,X)} {t : C(S × E,X)}

namespace Tube

variable (T : Tube i t)

include T in
theorem pair : OpenPair i t where
  left := T.exterior
  right := T.tube
  union x := by
    rw [T.outside]
    by_cases h : x ∈ range (fun a : S => t (a,0))
    · obtain ⟨a,rfl⟩ := h
      exact Or.inr ⟨(a,0),rfl⟩
    exact Or.inl h

include T in
lemma away (x : S) (y : E) : t (x,y) ∈ range i ↔ y ≠ 0 := by
  rw [T.outside]
  constructor
  · intro h e
    exact h ⟨x,by rw [e]⟩
  intro h
  rintro ⟨v,hv⟩
  exact h (congrArg Prod.snd (T.tube.injective hv)).symm

lemma image : range (t.comp punctured) = T.pair.cover.W := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(T.away x y.val).mpr y.property,⟨(x,y.val),rfl⟩⟩
  rintro ⟨h,⟨⟨x,y⟩,rfl⟩⟩
  exact ⟨(x,⟨y,(T.away x y).mp h⟩),rfl⟩

def overlap : (S × Punctured) ≃ₜ T.pair.cover.W :=
  let e : IsEmbedding (t.comp punctured) :=
    T.tube.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  e.toHomeomorph.trans (Homeomorph.setCongr T.image)

def shell : ContinuousMap.HomotopyEquiv (S × S) T.pair.cover.W :=
  ((ContinuousMap.HomotopyEquiv.refl S).prodCongr radial).trans T.overlap.toHomotopyEquiv

lemma shell_apply (x : S × S) : (T.shell.toFun x).val = t (x.1,x.2.val) := by
  change t (x.1,(radial.toFun x.2).val) = _
  rw [radial_apply]

/-- The actual lift, determined by the two embeddings. -/
def lift : C(S × S,U) :=
  T.exterior.isEmbedding.toHomeomorph.symm.toContinuousMap.comp
    (T.pair.cover.left.comp T.shell.toFun)

lemma lift_spec (x : S × S) : i (T.lift x) = t (x.1,x.2.val) := by
  have he := T.exterior.isEmbedding.toHomeomorph.apply_symm_apply
    (T.pair.cover.left (T.shell.toFun x))
  exact (congrArg (fun u : range i => u.val) he).trans (T.shell_apply x)

end Tube
end TwoLink.Singular.Cut
