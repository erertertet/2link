module

public import TwoLink.External.SingularSphere

/-!
# A sign from exchanging the two pieces of a cover

Write the image of a cycle using the pieces in reversed order. The
cycle on the intersection then has reversed sign. For contractible
pieces the Mayer–Vietoris boundary is injective.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open Ambient (H)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

structure Exchange (c : Cover X) (f : C(X,X)) : Prop where
  uv : MapsTo f c.U c.V
  vu : MapsTo f c.V c.U

namespace Exchange

variable {c : Cover X} {f : C(X,X)} (h : Exchange c f)

def toV : C(c.U,c.V) :=
  ⟨fun x => ⟨f x.val,h.uv x.property⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def toU : C(c.V,c.U) :=
  ⟨fun x => ⟨f x.val,h.vu x.property⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def overlap : C(c.W,c.W) :=
  ⟨fun x => ⟨f x.val,h.vu x.property.2,h.uv x.property.1⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem paste (a : Chain n c.U) (b : Chain n c.V) :
    c.paste (push n h.toU b) (push n h.toV a) = push n f (c.paste a b) := by
  rw [Cover.paste,Cover.paste,map_add,← push_comp,← push_comp,← push_comp,← push_comp,add_comm]
  rfl

theorem reverse (z : H (n+1) X) :
    c.δ n (Ambient.push (n+1) f z) = -Ambient.push n h.overlap (c.δ n z) := by
  obtain ⟨a,b,w,hz,hw,ha,hb⟩ := c.connects z
  apply (c.connects _).unique
  refine ⟨push _ h.toU b,push _ h.toV a,-push _ h.overlap w,?_,(hw.push _).neg,?_,?_⟩
  · rw [h.paste]; exact hz.push f
  · rw [d_push,hb,map_neg,map_neg,← push_comp,← push_comp]
    rfl
  · rw [d_push,ha,map_neg,neg_neg,← push_comp,← push_comp]
    rfl

theorem negate [ContractibleSpace c.U] [ContractibleSpace c.V]
    (k : ContinuousMap.Homotopy (.id c.W) h.overlap) (z : H (n+1) X) :
    Ambient.push (n+1) f z = -z := by
  have : Subsingleton (H (n+1) c.U) := contractible_homology _ _
  have : Subsingleton (H (n+1) c.V) := contractible_homology _ _
  apply c.δ_injective (n := n)
  rw [h.reverse,← Ambient.push_homotopy n k,Ambient.push_id,map_neg]

end Exchange
end TwoLink.External.Diag
