module

public import TwoLink.External.SingularHZero

/-!
# Mayer–Vietoris in open embedding coordinates

Transport the cover computation to two open embeddings. The overlap
can be parametrized up to homotopy equivalence. The comparison maps
to both coordinate spaces remain explicit.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Topology Set Function
open Ambient (H)

variable {X U V W : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace W] {n : ℕ}

structure OpenPair (i : C(U,X)) (t : C(V,X)) : Prop where
  left : IsOpenEmbedding i
  right : IsOpenEmbedding t
  union : ∀ x, x ∈ range i ∨ x ∈ range t

namespace OpenPair

variable {i : C(U,X)} {t : C(V,X)} (P : OpenPair i t)

def cover : Cover X := ⟨_,_,P.left.isOpen_range,P.right.isOpen_range,P.union⟩

def toLeft : ContinuousMap.HomotopyEquiv U P.cover.U :=
  P.left.isEmbedding.toHomeomorph.toHomotopyEquiv

def toRight : ContinuousMap.HomotopyEquiv V P.cover.V :=
  P.right.isEmbedding.toHomeomorph.toHomotopyEquiv

lemma left_map (a : H n U) :
    Ambient.push n (.subtypeVal P.cover.U) (induced n P.toLeft a) = Ambient.push n i a := by
  change Ambient.push n _ (Ambient.push n P.toLeft.toFun _) = _
  rw [← Ambient.push_comp]
  rfl

lemma right_map (b : H n V) :
    Ambient.push n (.subtypeVal P.cover.V) (induced n P.toRight b) = Ambient.push n t b := by
  change Ambient.push n _ (Ambient.push n P.toRight.toFun _) = _
  rw [← Ambient.push_comp]
  rfl

theorem split (e : ContinuousMap.HomotopyEquiv W P.cover.W)
    [Subsingleton (H n W)] (x : H (n+1) X) :
    ∃ a b, x = Ambient.push (n+1) i a + Ambient.push (n+1) t b := by
  have hz : P.cover.δ n x = 0 :=
    (induced n e).symm.injective (Subsingleton.elim _ _)
  obtain ⟨u,v,h⟩ := (P.cover.δ_eq_zero _).mp hz
  obtain ⟨a,rfl⟩ := (induced (n+1) P.toLeft).surjective u
  obtain ⟨b,rfl⟩ := (induced (n+1) P.toRight).surjective v
  exact ⟨a,b,by rwa [P.left_map,P.right_map] at h⟩

theorem kernel (e : ContinuousMap.HomotopyEquiv W P.cover.W) (l : C(W,U)) (r : C(W,V))
    (hl : ∀ w, i (l w) = (e.toFun w).val) (hr : ∀ w, t (r w) = (e.toFun w).val)
    {a : H n U} {b : H n V} (h : Ambient.push n i a + Ambient.push n t b = 0) :
    ∃ z : H n W, a = Ambient.push n l z ∧ b = -Ambient.push n r z := by
  rw [← P.left_map,← P.right_map] at h
  obtain ⟨v,ha,hb⟩ := (P.cover.sum_eq_zero _ _).mp h
  obtain ⟨z,rfl⟩ := (induced n e).surjective v
  have hl' : P.cover.left.comp e.toFun = P.toLeft.toFun.comp l :=
    ContinuousMap.ext fun w => Subtype.ext (hl w).symm
  have hr' : P.cover.right.comp e.toFun = P.toRight.toFun.comp r :=
    ContinuousMap.ext fun w => Subtype.ext (hr w).symm
  refine ⟨z,(induced n P.toLeft).injective (ha.trans ?_),
    (induced n P.toRight).injective (hb.trans ?_)⟩
  · change Ambient.push n _ (Ambient.push n e.toFun _) =
      Ambient.push n P.toLeft.toFun (Ambient.push n l z)
    rw [← Ambient.push_comp,← Ambient.push_comp,hl']
  rw [map_neg]
  change -Ambient.push n _ (Ambient.push n e.toFun _) =
    -Ambient.push n P.toRight.toFun (Ambient.push n r z)
  rw [← Ambient.push_comp,← Ambient.push_comp,hr']

end OpenPair

/-- Maps into a contractible space are homotopic. -/
lemma homotopic_into [ContractibleSpace V] (f g : C(U,V)) : f.Homotopic g := by
  obtain ⟨v,h⟩ := id_nullhomotopic V
  exact (h.comp (ContinuousMap.Homotopic.refl f)).trans
    (h.comp (ContinuousMap.Homotopic.refl g)).symm

def product_inclusion (U : Type) [TopologicalSpace U] [ContractibleSpace V] (v : V) :
    ContinuousMap.HomotopyEquiv U (U × V) where
  toFun := (ContinuousMap.id _).prodMk (.const _ v)
  invFun := .fst
  left_inv := .refl _
  right_inv := (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(U × V,U))).prodMk
    (homotopic_into (.const _ v) .snd)

end TwoLink.Singular
