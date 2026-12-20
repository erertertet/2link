module

public import TwoLink.External.SingularChains

/-!
# Comparison with mathlib's singular chain complex

The coproduct of one copy of ℤ per simplex identifies with the free
abelian group on the continuous simplices. This identification commutes
with all differentials and continuous maps.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

namespace Compare

abbrev Z := ModuleCat.of ℤ ℤ

abbrev ss (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

abbrev complex (X : Type) [TopologicalSpace X] := (ss X).chainComplex Z

abbrev map (f : C(X,Y)) := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Z

def translate (n : ℕ) (X : Type) [TopologicalSpace X] :
    (ss X) _⦋n⦌ ≃ Simplex n X := TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)

lemma translate_face (σ : Simplex (n+1) X) (i : Fin (n+2)) :
    (translate n X).symm (face σ i) = (ss X).δ i ((translate (n+1) X).symm σ) := rfl

lemma translate_push (f : C(X,Y)) (σ : Simplex n X) :
    (translate n Y).symm (f.comp σ) =
      (TopCat.toSSet.map (TopCat.ofHom f)).app _ ((translate n X).symm σ) := rfl

def toCat (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X →+ (complex X).X n :=
  lift fun σ => ((ss X).ιChainComplex (R := Z) ((translate n X).symm σ)).hom 1

lemma toCat_single (σ : Simplex n X) :
    toCat n X (single σ) =
      ((ss X).ιChainComplex (R := Z) ((translate n X).symm σ)).hom 1 := lift_single _ _

def fromCat (n : ℕ) (X : Type) [TopologicalSpace X] :
    (complex X).X n ⟶ ModuleCat.of ℤ (Chain n X) :=
  Sigma.desc (f := fun _ : (ss X) _⦋n⦌ => Z)
    (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (single (translate n X x))))

lemma fromCat_ι (x : (ss X) _⦋n⦌) :
    ((ss X).ιChainComplex x ≫ fromCat n X).hom 1 = single (translate n X x) := by
  unfold fromCat SSet.ιChainComplex
  rw [Sigma.ι_comp_desc]
  exact one_smul ℤ _

lemma fromCat_toCat (x : Chain n X) : (fromCat n X).hom (toCat n X x) = x := by
  have he : (fromCat n X).hom.toAddMonoidHom.comp (toCat n X) = AddMonoidHom.id _ := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,toCat_single]
    exact (fromCat_ι _).trans (congrArg single ((translate n X).apply_symm_apply σ))
  exact DFunLike.congr_fun he x

def toCatLinear (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X →ₗ[ℤ] (complex X).X n where
  __ := toCat n X
  map_smul' k x := by
    refine (map_zsmul (toCat n X) k x).trans ?_
    have h := Int.cast_smul_eq_zsmul ℤ k (toCat n X x)
    rw [Int.cast_id] at h
    exact h.symm

lemma toCat_fromCat (x : (complex X).X n) : toCat n X ((fromCat n X).hom x) = x := by
  have he : fromCat n X ≫ ModuleCat.ofHom (toCatLinear n X) = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext (X := ss X) (R := Z)
    intro σ
    rw [← Category.assoc,Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change toCat n X (((ss X).ιChainComplex σ ≫ fromCat n X).hom 1) = _
    rw [fromCat_ι,toCat_single,Equiv.symm_apply_apply]
  exact congrArg (fun f : (complex X).X n ⟶ (complex X).X n => f.hom x) he

def equiv (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X ≃+ (complex X).X n where
  toFun := toCat n X
  invFun := (fromCat n X).hom
  left_inv := fromCat_toCat
  right_inv := toCat_fromCat
  map_add' := map_add _

lemma toCat_push (f : C(X,Y)) (c : Chain n X) :
    toCat n Y (push n f c) = ((map f).f n).hom (toCat n X c) := by
  have he : (toCat n Y).comp (push n f) =
      ((map f).f n).hom.toAddMonoidHom.comp (toCat n X) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,push_single,toCat_single,
      toCat_single,translate_push]
    exact congrArg (fun u : Z ⟶ (complex Y).X n => u.hom 1)
      ((ss X).ι_chainComplexMap_f (ss Y) (TopCat.toSSet.map (TopCat.ofHom f)) Z
        ((translate n X).symm σ)).symm
  exact DFunLike.congr_fun he c

lemma toCat_d (c : Chain (n+1) X) :
    toCat n X (d n c) = ((complex X).d (n+1) n).hom (toCat (n+1) X c) := by
  have he : (toCat n X).comp (d n) =
      ((complex X).d (n+1) n).hom.toAddMonoidHom.comp (toCat (n+1) X) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,d_single,map_sum,map_zsmul,toCat_single,translate_face]
    have e := congrArg (fun u : Z ⟶ (complex X).X n => u.hom 1)
      ((ss X).ιChainComplex_d Z ((translate (n+1) X).symm σ))
    dsimp only at e
    rw [ModuleCat.hom_sum,LinearMap.sum_apply] at e
    simp only [ModuleCat.hom_zsmul] at e
    exact e.symm
  exact DFunLike.congr_fun he c

end Compare

open Compare

lemma d_d (c : Chain (n+2) X) : d n (d (n+1) c) = 0 := by
  apply (equiv n X).injective
  rw [map_zero]
  change toCat n X _ = _
  rw [toCat_d,toCat_d]
  exact congrArg (fun u : (complex X).X (n+2) ⟶ (complex X).X n =>
    u.hom (toCat (n+2) X c)) ((complex X).d_comp_d _ _ _)

def boundary (n : ℕ) : Chain (n+2) X →+ Cycles n X :=
  (d (n+1)).codRestrict _ (fun c => d_d c)

@[simp] lemma boundary_val (x : Chain (n+2) X) :
    (boundary n x).val = d (n+1) x := rfl

end TwoLink.Singular
