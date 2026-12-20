module

public import TwoLink.External.SingularHZero
public import TwoLink.External.SingularFiniteGroup

/-!
# Compact support control in Mayer–Vietoris

When a map carries each open set of a binary cover into its counterpart,
the connecting homomorphism is natural, even for a strict refinement.
This lets us test finite generation of an image using a larger intermediate
cover, with a degree drop on the overlap.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Set
open Ambient (H)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}

namespace Cover

variable (C : Cover X) (D : Cover Y) (f : C(X,Y))

def restrictMap {s : Set X} {t : Set Y} (h : MapsTo f s t) : C(s,t) :=
  ⟨fun x => ⟨f x.val,h x.property⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma restrictMap_push {s : Set X} {t : Set Y} (h : MapsTo f s t) (a : Chain n s) :
    push n f (push n (.subtypeVal s) a) =
      push n (.subtypeVal t) (push n (restrictMap f h) a) := by
  rw [← push_comp,← push_comp]
  rfl

lemma maps_overlap (hu : MapsTo f C.U D.U) (hv : MapsTo f C.V D.V) :
    MapsTo f C.W D.W := fun _ hx => ⟨hu hx.1,hv hx.2⟩

theorem δ_refine (hu : MapsTo f C.U D.U) (hv : MapsTo f C.V D.V) (x : H (n+1) X) :
    D.δ n (Ambient.push (n+1) f x) =
      Ambient.push n (restrictMap f (C.maps_overlap D f hu hv)) (C.δ n x) := by
  obtain ⟨a,b,z,hx,hy,ha,hb⟩ := C.connects x
  refine (D.connects _).unique
    ⟨push _ (restrictMap f hu) a,push _ (restrictMap f hv) b,
      push _ (restrictMap f (C.maps_overlap D f hu hv)) z,?_,hy.push _,?_,?_⟩
  · have he := hx.push f
    erw [paste,map_add,restrictMap_push f hu,restrictMap_push f hv] at he
    exact he
  · erw [d_push,ha,← push_comp,← push_comp]
    rfl
  erw [d_push,hb,map_neg,← push_comp,← push_comp]
  rfl

theorem zero_split (x : H 0 X) :
    ∃ u v, x = Ambient.push 0 (.subtypeVal C.U) u + Ambient.push 0 (.subtypeVal C.V) v := by
  obtain ⟨c,rfl⟩ := classZero_surjective x
  have hs : Small C.pieces c := by
    intro σ _
    obtain ⟨i,hi⟩ := C.covered (σ HZero.base)
    refine ⟨i,?_⟩
    rintro _ ⟨s,rfl⟩
    rwa [Subsingleton.elim s HZero.base]
  obtain ⟨a,b,rfl⟩ := C.paste_of_small hs
  exact ⟨classZero a,classZero b,by rw [paste,map_add,push_classZero,push_classZero]⟩

theorem smallImage_refine (hu : MapsTo f C.U D.U) (hv : MapsTo f C.V D.V) (g : C(Y,Z))
    (hp : SmallImage (Ambient.push n (g.comp (.subtypeVal D.U))))
    (hq : SmallImage (Ambient.push n (g.comp (.subtypeVal D.V))))
    (hw : ∀ k, k+1 = n →
      SmallImage (Ambient.push k (restrictMap f (C.maps_overlap D f hu hv)))) :
    SmallImage (Ambient.push n (g.comp f)) := by
  cases n with
  | zero =>
    apply SmallImage.of_add hp hq
    intro a
    obtain ⟨l,r,h⟩ := D.zero_split (Ambient.push 0 f a)
    exact ⟨l,r,by rw [Ambient.push_comp,h,map_add,Ambient.push_comp,Ambient.push_comp]⟩
  | succ n =>
    have hd : SmallImage ((D.δ n).comp (Ambient.push (n+1) f)) := by
      apply SmallImage.of_factor (hw n rfl)
      exact fun x => ⟨C.δ n x,C.δ_refine D f hu hv x⟩
    have he : Ambient.push (n+1) (g.comp f) =
        (Ambient.push (n+1) g).comp (Ambient.push (n+1) f) :=
      AddMonoidHom.ext (Ambient.push_comp _ _ _)
    rw [he]
    apply SmallImage.of_exact _ _ _ hd hp hq
    intro b hb
    obtain ⟨l,r,h⟩ := (D.δ_eq_zero b).mp hb
    exact ⟨l,r,by rw [h,map_add,Ambient.push_comp,Ambient.push_comp]⟩

end Cover

/-- The homology map of an inclusion has finitely generated image. -/
def InclFG (n : ℕ) {U T : Set X} (h : U ⊆ T) := SmallImage (Ambient.push n (.inclusion h))

namespace InclFG

variable {A B U V T : Set X}

theorem mono (ha : A ⊆ U) {hu : U ⊆ T} (h : InclFG n hu) :
    InclFG n (ha.trans hu) := by
  apply SmallImage.of_factor h
  intro x
  exact ⟨_,Ambient.push_comp n (.inclusion ha) (.inclusion hu) x⟩

private abbrev binary (ha : IsOpen A) (hb : IsOpen B) : Cover ↥(A ∪ B) where
  U := Subtype.val ⁻¹' A
  V := Subtype.val ⁻¹' B
  ou := ha.preimage continuous_subtypeVal
  ov := hb.preimage continuous_subtypeVal
  cover x := x.property

/-- Control the two pieces at the ambient scale, and the overlap at the
intermediate scale. In degree zero the last condition is vacuous. -/
theorem union (ha : IsOpen A) (hb : IsOpen B) (hu : IsOpen U) (hv : IsOpen V)
    (au : A ⊆ U) (bv : B ⊆ V) {ut : U ⊆ T} {vt : V ⊆ T}
    (p : InclFG n ut) (q : InclFG n vt)
    (w : ∀ k, k+1 = n → InclFG k (inter_subset_inter au bv)) :
    InclFG n (union_subset (au.trans ut) (bv.trans vt)) := by
  let C := binary ha hb
  let D := binary hu hv
  let f := ContinuousMap.inclusion (union_subset_union au bv)
  let g := ContinuousMap.inclusion (union_subset ut vt)
  have hf : MapsTo f C.U D.U := fun _ hx => au hx
  have hg : MapsTo f C.V D.V := fun _ hx => bv hx
  apply C.smallImage_refine D f hf hg g
  · apply SmallImage.of_factor p
    intro a
    exact ⟨_,Ambient.push_comp n (.restrictPreimage (.subtypeVal (U ∪ V)) U) (.inclusion ut) a⟩
  · apply SmallImage.of_factor q
    intro b
    exact ⟨_,Ambient.push_comp n (.restrictPreimage (.subtypeVal (U ∪ V)) V) (.inclusion vt) b⟩
  intro k hk
  let l : C(C.W,↥(A ∩ B)) := .restrictPreimage (.subtypeVal (A ∪ B)) (A ∩ B)
  let r : C(↥(U ∩ V),D.W) :=
    ⟨fun x => ⟨⟨x.val,Or.inl x.property.1⟩,x.property⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  let i := ContinuousMap.inclusion (inter_subset_inter au bv)
  apply SmallImage.of_factor (SmallImage.postcomp (w k hk) (Ambient.push k r))
  intro x
  refine ⟨Ambient.push k l x,?_⟩
  change Ambient.push k (r.comp (i.comp l)) x = Ambient.push k r (Ambient.push k i _)
  rw [Ambient.push_comp,Ambient.push_comp]

end InclFG

end TwoLink.Singular
