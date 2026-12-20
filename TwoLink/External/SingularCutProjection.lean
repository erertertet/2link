module

public import TwoLink.External.SingularHZero

/-!
# Naturality of Mayer–Vietoris and product projections

Pullback of a binary cover makes its connecting homomorphism natural.
For a product projection, the overlap is again a product. Its zeroth
homology projects injectively when the other factor is path connected.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Function
open Ambient (H)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}

lemma pt_eq_of_path {x y : X} (p : Path x y) : pt x = pt y := by
  let h : ContinuousMap.Homotopy (ContinuousMap.const Unit x) (ContinuousMap.const Unit y) :=
    ⟨⟨fun q => p q.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
  exact (push_pt (ContinuousMap.const Unit x) ()).symm.trans
    ((DFunLike.congr_fun (Ambient.push_homotopy 0 h) (pt ())).trans
      (push_pt (ContinuousMap.const Unit y) ()))

lemma maps_eq_zero_dim {f g : C(X,Y)} (h : ∀ x, Joined (f x) (g x)) :
    Ambient.push 0 f = Ambient.push 0 g := by
  have e : (Ambient.push 0 f).comp classZero = (Ambient.push 0 g).comp classZero := by
    apply chain_ext
    intro σ
    let x := σ HZero.base
    have he : σ = ContinuousMap.const _ x :=
      ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _)
    rw [he,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    change Ambient.push 0 f (pt x) = Ambient.push 0 g (pt x)
    rw [push_pt,push_pt]
    exact pt_eq_of_path (h x).some
  exact AddMonoidHom.ext (classZero_surjective.forall.mpr fun _ => DFunLike.congr_fun e _)

namespace Cover

variable (C : Cover X) (f : C(Y,X))

abbrev pre : Cover Y where
  U := f ⁻¹' C.U
  V := f ⁻¹' C.V
  ou := C.ou.preimage f.continuous
  ov := C.ov.preimage f.continuous
  cover y := C.cover (f y)

def restrictTo (f : C(Y,X)) (s : Set X) : C(↥(f ⁻¹' s), s) :=
  ⟨fun y => ⟨f y.val,y.property⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma restrict_push (s : Set X) (a : Chain n (f ⁻¹' s)) :
    push n f (push n (.subtypeVal _) a) = push n (.subtypeVal s) (push n (restrictTo f s) a) := by
  rw [← push_comp,← push_comp]
  rfl

theorem δ_natural (x : H (n+1) Y) :
    C.δ n (Ambient.push (n+1) f x) =
      Ambient.push n (restrictTo f C.W) ((C.pre f).δ n x) := by
  obtain ⟨a,b,z,hx,hy,ha,hb⟩ := (C.pre f).connects x
  refine (C.connects _).unique
    ⟨push _ (restrictTo f C.U) a,push _ (restrictTo f C.V) b,push _ (restrictTo f C.W) z,
      ?_,hy.push _,?_,?_⟩
  · have he := hx.push f
    erw [paste,map_add,restrict_push f C.U,restrict_push f C.V] at he
    exact he
  · erw [d_push,ha,← push_comp,← push_comp]
    rfl
  erw [d_push,hb,map_neg,← push_comp,← push_comp]
  rfl

end Cover

namespace Product

def fst (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,X) := .fst

def vertical (x : X) : C(Y,X × Y) :=
  ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

def horizontal (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

def piece (s : Set X) (Y : Type) [TopologicalSpace Y] :
    ↥(fst X Y ⁻¹' s) ≃ₜ (s × Y) where
  toFun x := (⟨x.val.1,x.property⟩,x.val.2)
  invFun x := ⟨(x.1.val,x.2),x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.fst.subtype_mk _).prodMk continuous_subtypeVal.snd
  continuous_invFun := (continuous_fst.subtypeVal.prodMk continuous_snd).subtype_mk _

lemma restrict_injective (s : Set X) (h : Injective (Ambient.push n (fst s Y))) :
    Injective (Ambient.push n (Cover.restrictTo (fst X Y) s)) := by
  intro a b e
  apply (induced n (piece s Y).toHomotopyEquiv).injective
  apply h
  change Ambient.push n _ (Ambient.push n _ _) = Ambient.push n _ (Ambient.push n _ _)
  rw [← Ambient.push_comp,← Ambient.push_comp]
  exact e

lemma fst_injective_zero [PathConnectedSpace Y] :
    Injective (Ambient.push 0 (fst X Y)) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have he : Ambient.push 0 ((horizontal y).comp (fst X Y)) =
      Ambient.push 0 (ContinuousMap.id _) := by
    apply maps_eq_zero_dim
    intro x
    let p := PathConnectedSpace.somePath y x.2
    exact ⟨⟨⟨fun t => (x.1,p t),continuous_const.prodMk p.continuous⟩,
      Prod.ext rfl p.source,Prod.ext rfl p.target⟩⟩
  intro a b e
  have h (z : H 0 (X × Y)) : Ambient.push 0 (horizontal y) (Ambient.push 0 (fst X Y) z) = z :=
    by rw [← Ambient.push_comp,he,Ambient.push_id]
  exact (h a).symm.trans ((congrArg _ e).trans (h b))

lemma fst_injective_of_equiv (e : ContinuousMap.HomotopyEquiv X Z)
    (h : Injective (Ambient.push n (fst Z Y))) : Injective (Ambient.push n (fst X Y)) := by
  intro a b he
  apply (induced n (e.prodCongr (.refl Y))).injective
  apply h
  change Ambient.push n _ (Ambient.push n _ _) = Ambient.push n _ (Ambient.push n _ _)
  rw [← Ambient.push_comp,← Ambient.push_comp]
  have eq := congrArg (Ambient.push n e.toFun) he
  rw [← Ambient.push_comp,← Ambient.push_comp] at eq
  exact eq

end Product
end TwoLink.Singular
