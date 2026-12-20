module

public import TwoLink.External.CrossSym

/-!
# Descending a chain product through Mayer–Vietoris

If the product of a fixed two-cycle with a class bounds, the product
with its connecting class also bounds. In a cover by contractible
sets, this descends a hypothetical vanishing product with a nonzero
sphere class to the sphere one dimension lower.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set
open Ambient (H)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q k : ℕ}

lemma Op.natural_right (u : Op 2 q k) (g : C(Y,Z)) (a : Chain 2 X) (b : Chain q Y) :
    u.mul a (push q g b) = push k ((ContinuousMap.id X).prodMap g) (u.mul a b) := by
  simpa only [push_id] using u.natural (.id X) g a b

def rightPiece (X : Type) [TopologicalSpace X] (V : Set Y) :
    (X × V) ≃ₜ ↥((Prod.snd : X × Y → Y) ⁻¹' V) where
  toFun x := ⟨(x.1,x.2.val),x.2.property⟩
  invFun x := (x.val.1,⟨x.val.2,x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk continuous_snd.subtypeVal).subtype_mk _
  continuous_invFun := continuous_subtypeVal.fst.prodMk
    (continuous_subtypeVal.snd.subtype_mk _)

lemma common_zero (c : Cover Y) {a : Chain (k+1) c.U} {b : Chain (k+1) c.V}
    {v : Chain k c.W} (hz : Represents (c.paste a b) 0)
    (ha : d k a = push k c.left v) (hb : d k b = -push k c.right v) :
    Represents v 0 := by
  have hv : Represents (push k c.left v) 0 := ha ▸ represents_boundary a
  obtain ⟨y,hy⟩ := c.left_rep hv
  have h : c.Connect (0 : H (k+1) Y) y := ⟨a,b,v,hz,hy,ha,hb⟩
  exact h.zero ▸ hy

variable (a : Chain 2 X) (L : Op 2 (q+1) (k+1)) (R : Op 2 q k)
    (T : Op 2 (q+2) (k+2))

def Commutes : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (b : Chain (q+1) Y), d k (L.mul a b) = R.mul a (d q b)

lemma descent (h : Commutes a L R) (c : Cover Y) (u : Chain (q+1) c.U)
    (v : Chain (q+1) c.V) (z : Chain q c.W)
    (hu : d q u = push q c.left z) (hv : d q v = -push q c.right z)
    (hz : Represents (L.mul a (c.paste u v)) 0) : Represents (R.mul a z) 0 := by
  let C := c.pre (ContinuousMap.snd : C(X × Y,Y))
  let f : C(X × c.U,C.U) := (rightPiece X c.U).toContinuousMap
  let g : C(X × c.V,C.V) := (rightPiece X c.V).toContinuousMap
  let e : C(X × c.W,C.W) := (rightPiece X c.W).toContinuousMap
  have he : Represents (push k e (R.mul a z)) 0 := by
    apply common_zero C (a := push _ f (L.mul a u)) (b := push _ g (L.mul a v))
    · rw [Cover.paste,← push_comp,← push_comp]
      rw [Cover.paste,map_add,L.natural_right,L.natural_right] at hz
      exact hz
    · rw [d_push,h,hu,R.natural_right,← push_comp,← push_comp]
      rfl
    · rw [d_push,h,hv,map_neg,map_neg,R.natural_right,← push_comp,← push_comp]
      rfl
  let r : C(C.W,X × c.W) := (rightPiece X c.W).symm.toContinuousMap
  have hr := he.push r
  rw [map_zero,← push_comp,show r.comp e =
    ContinuousMap.id (X × c.W) from ContinuousMap.ext fun _ => rfl,push_id] at hr
  exact hr

lemma replace_right (h : Commutes a L R) {b c : Chain q Y} {y : H q Y}
    (hb : Represents b y) (hc : Represents c y) (hz : Represents (R.mul a b) 0) :
    Represents (R.mul a c) 0 := by
  obtain ⟨w,hw⟩ := (hc.eq_iff hb).mp rfl
  have he := (represents_boundary (L.mul a w)).add hz
  rw [h,hw,map_sub,sub_add_cancel,zero_add] at he
  exact he

lemma descent_equiv (hL : Commutes a L R) (hT : Commutes a T L)
    (c : Cover Y) [ContractibleSpace c.U] [ContractibleSpace c.V]
    (e : ContinuousMap.HomotopyEquiv c.W Z) {b : Chain (q+1) Y} {y : H (q+1) Y}
    (hb : Represents b y) (hy : y ≠ 0) (hz : Represents (L.mul a b) 0) :
    ∃ (w : Chain q Z) (t : H q Z), Represents w t ∧ t ≠ 0 ∧ Represents (R.mul a w) 0 := by
  have : Subsingleton (H (q+1) c.U) := contractible_homology _ _
  have : Subsingleton (H (q+1) c.V) := contractible_homology _ _
  obtain ⟨u,v,z,hc,hr,hu,hv⟩ := c.connects y
  have he := descent a L R hL c u v z hu hv (replace_right a T L hT hb hc hz)
  refine ⟨_,_,hr.push e.toFun,?_,?_⟩
  · intro ht
    apply hy
    apply c.δ_injective (n := q)
    apply (induced q e).injective
    rw [map_zero,map_zero]
    exact ht
  · rw [R.natural_right]
    simpa only [map_zero] using he.push ((ContinuousMap.id X).prodMap e.toFun)

end TwoLink.Singular.Cross
