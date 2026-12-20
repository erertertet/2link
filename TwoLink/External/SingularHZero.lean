module

public import TwoLink.External.SingularMV
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Zeroth homology and a cover with two overlap components

When two contractible sets in a binary open cover intersect in two
contractible components, the connecting map identifies H₁ with ℤ.
The integer counts the coefficient over the first component and the
coefficient over the second is its negative.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Function
open scoped Classical
open Ambient (H)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma induced_inverse (n : ℕ) (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (.id X)) (x : H n X) :
    Ambient.push n g (Ambient.push n f x) = x := by
  obtain ⟨k⟩ := h
  rw [← Ambient.push_comp,Ambient.push_homotopy n k,Ambient.push_id]

def induced (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) : H n X ≃+ H n Y where
  toFun := Ambient.push n e.toFun
  invFun := Ambient.push n e.invFun
  left_inv := induced_inverse _ _ _ e.left_inv
  right_inv := induced_inverse _ _ _ e.right_inv
  map_add' := map_add _

lemma contractible_homology (n : ℕ) (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (H (n+1) X) := by
  have : Subsingleton (H (n+1) Unit) := ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) (n+1) (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (Nat.succ_ne_zero _))
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (induced (n+1) e).injective.subsingleton

def pt (x : X) : H 0 X := classZero (single (ContinuousMap.const _ x))

lemma push_pt (f : C(X,Y)) (x : X) : Ambient.push 0 f (pt x) = pt (f x) := by
  rw [pt,push_classZero,push_single]
  rfl

lemma pt_eq [ContractibleSpace X] (x y : X) : pt x = pt y := by
  obtain ⟨z,⟨h⟩⟩ := id_nullhomotopic X
  have e (t : X) : pt t = pt z := by
    rw [← Ambient.push_id 0 (pt t),Ambient.push_homotopy 0 h,push_pt]
    rfl
  exact (e x).trans (e y).symm

namespace HZero

def base : Delta 0 := center 0

def count (f : X → ℤ) (h : ∀ (σ : Simplex 1 X) s t, f (σ s) = f (σ t)) : H 0 X →+ ℤ :=
  classZero.liftOfSurjective classZero_surjective ⟨lift fun σ => f (σ base),by
    intro c hc
    obtain ⟨b,rfl⟩ := (represents_zero_dim c).zero_iff.mp hc
    have e : (lift (fun σ : Simplex 0 X => f (σ base))).comp (d 0) = 0 := by
      apply chain_ext
      intro σ
      rw [AddMonoidHom.comp_apply,d_edge,map_sub,lift_single,lift_single,face_apply,face_apply,
        h σ (incl 0 base) (incl 1 base),sub_self]
      rfl
    exact DFunLike.congr_fun e b⟩

lemma count_pt (f : X → ℤ) (h : ∀ (σ : Simplex 1 X) s t, f (σ s) = f (σ t)) (x : X) :
    count f h (pt x) = f x := by simp [count,pt]

def mass (X : Type) [TopologicalSpace X] : H 0 X →+ ℤ := count (fun _ => 1) (fun _ _ _ => rfl)

@[simp] lemma mass_pt (x : X) : mass X (pt x) = 1 := count_pt _ _ _

def weight [TotallyDisconnectedSpace Y] (f : C(X,Y)) (a : Y) : H 0 X →+ ℤ :=
  count (fun x => if f x = a then 1 else 0) fun σ s t => by
    have e : f (σ s) = f (σ t) :=
      (isPreconnected_range (f.comp σ).continuous).subsingleton
        ⟨s,rfl⟩ ⟨t,rfl⟩
    rw [e]

lemma weight_pt [TotallyDisconnectedSpace Y] (f : C(X,Y)) (a : Y) (x : X) :
    weight f a (pt x) = if f x = a then 1 else 0 := count_pt _ _ _

theorem pair_span (a b : Y) (h : ∀ y, y = a ∨ y = b) (x : H 0 Y) :
    ∃ m n : ℤ, x = m • pt a + n • pt b := by
  obtain ⟨c,rfl⟩ := classZero_surjective x
  rw [chain_sum c,map_sum]
  have he (σ : Simplex 0 Y) : classZero (single σ) = pt (σ base) := by
    have ht : σ = ContinuousMap.const _ (σ base) :=
      ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _)
    exact congrArg (fun k : Simplex 0 Y => classZero (single k)) ht
  generalize c.support = s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert σ s hs ih =>
    obtain ⟨m,n,e⟩ := ih
    rw [Finset.sum_insert hs,e,map_zsmul,he]
    rcases h (σ base) with h|h
    · exact ⟨c σ + m,n,by rw [h,add_zsmul,add_assoc]⟩
    exact ⟨m,c σ + n,by rw [h,add_zsmul]; abel⟩

theorem pair_span_of_equiv (e : ContinuousMap.HomotopyEquiv X Y) (a b : Y)
    (h : ∀ y, y = a ∨ y = b) (x : H 0 X) :
    ∃ m n : ℤ, x = m • pt (e.invFun a) + n • pt (e.invFun b) := by
  obtain ⟨m,n,he⟩ := pair_span a b h (Ambient.push 0 e.toFun x)
  have eq := congrArg (Ambient.push 0 e.invFun) he
  rw [induced_inverse 0 _ _ e.left_inv,map_add,map_zsmul,map_zsmul,push_pt,push_pt] at eq
  exact ⟨m,n,eq⟩

end HZero

namespace Cover

open HZero

variable (C : Cover X) [ContractibleSpace C.U] [ContractibleSpace C.V]
  [TotallyDisconnectedSpace Y] (e : ContinuousMap.HomotopyEquiv C.W Y)
  (a b : Y) (ne : b ≠ a) (h : ∀ y, y = a ∨ y = b)

omit [ContractibleSpace C.U] [ContractibleSpace C.V] in
lemma value (y : Y) : e.toFun (e.invFun y) = y := by
  obtain ⟨k⟩ := e.right_inv
  exact (isPreconnected_range (k.evalAt y).continuous).subsingleton
    ⟨0,(k.evalAt y).source⟩ ⟨1,(k.evalAt y).target⟩

def coefficient : H 1 X →+ ℤ := (weight e.toFun a).comp (C.δ 0)

include ne h in
lemma coefficient_injective : Injective (C.coefficient e a) := by
  have : Subsingleton (H 1 C.U) := contractible_homology 0 _
  have : Subsingleton (H 1 C.V) := contractible_homology 0 _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨m,n,eq⟩ := pair_span_of_equiv e a b h (C.δ 0 x)
  have hh := ((C.mem_range_δ _).mp (show C.δ 0 x ∈ (C.δ 0).range from ⟨x,rfl⟩)).1
  have tot := congrArg (mass C.U) hh
  rw [eq,map_add,map_zsmul,map_zsmul,push_pt,push_pt,map_add,map_zsmul,map_zsmul,
    mass_pt,mass_pt,map_zero] at tot
  change weight e.toFun a (C.δ 0 x) = 0 at hx
  rw [eq,map_add,map_zsmul,map_zsmul,weight_pt,weight_pt,C.value e,C.value e,
    ite_eq_left rfl,ite_eq_right ne] at hx
  simp only [zsmul_eq_mul,Int.cast_id,mul_one,mul_zero,add_zero] at hx tot
  apply C.δ_injective (n:=0)
  rw [map_zero,eq,hx,show n = 0 by omega,zero_smul,zero_smul,add_zero]

include ne in
lemma coefficient_surjective : Surjective (C.coefficient e a) := by
  let p := e.invFun a
  let q := e.invFun b
  have h (f : Type) [TopologicalSpace f] [ContractibleSpace f] (g : C(C.W,f)) :
      Ambient.push 0 g (pt p - pt q) = 0 := by
    rw [map_sub,push_pt,push_pt,pt_eq _ (g q),sub_self]
  obtain ⟨x,hx⟩ := (C.mem_range_δ (pt p - pt q)).mpr ⟨h _ _,h _ _⟩
  have he : C.coefficient e a x = 1 := by
    change weight e.toFun a (C.δ 0 x) = 1
    rw [hx,map_sub,weight_pt,weight_pt]
    unfold p q
    rw [C.value e,C.value e,ite_eq_left rfl,ite_eq_right ne,sub_zero]
  intro z
  exact ⟨z • x,by rw [map_zsmul,he,zsmul_eq_mul,Int.cast_id,mul_one]⟩

include ne h in
def firstEquiv : H 1 X ≃+ ℤ :=
  AddEquiv.ofBijective (C.coefficient e a)
    ⟨C.coefficient_injective e a b ne h,C.coefficient_surjective e a b ne⟩

end Cover
end TwoLink.Singular
