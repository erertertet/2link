module

public import TwoLink.ParafreeProof.Frame
public import TwoLink.FreeCore

/-!
# Nielsen transformations adapted to a primitive character

Use a basis element of least strictly positive height among all bases,
then divide all the other heights with remainder.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {G F I J : Type} [Group G] [Group F] {p : ℕ}

theorem PComparison.reindex {j : G →* F} (cmp : PComparison p j) {B : Type} [Group B]
    (e : B →* G) (he : Function.Bijective e) : PComparison p (j.comp e) := by
  let m := MulEquiv.ofBijective e he
  intro Q _ _ hQ
  constructor
  · intro f g eqn
    apply (cmp Q hQ).1
    ext x
    obtain ⟨a,rfl⟩ := he.2 x
    exact DFunLike.congr_fun eqn a
  · intro f
    obtain ⟨g,hg⟩ := (cmp Q hQ).2 (f.comp m.symm.toMonoidHom)
    refine ⟨g,MonoidHom.ext fun a =>
      (DFunLike.congr_fun hg (e a)).trans (congrArg f (m.symm_apply_apply _))⟩

theorem all_of_basis {x : I → G} (h : Function.Surjective (FreeGroup.lift x))
    (B : Subgroup G) (he : ∀ i, x i ∈ B) : B = ⊤ := by
  apply top_unique
  intro g hg
  clear hg
  obtain ⟨w,rfl⟩ := h g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact B.one_mem
  | of i => rw [FreeGroup.lift_apply_of]; exact he _
  | inv_of _ ih => rw [map_inv]; exact B.inv_mem ih
  | mul _ _ ih ik => rw [map_mul]; exact B.mul_mem ih ik

namespace Nielsen

open Gradient

def shear (i : I) (k : I → ℤ) : FreeGroup I →* FreeGroup I :=
  FreeGroup.lift (fun j => FreeGroup.of j * FreeGroup.of i ^ k j)

lemma shear_inverse {i : I} {k : I → ℤ} (h : k i = 0) :
    (shear i k).comp (shear i (-k)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply,shear,FreeGroup.lift_apply_of,map_mul,map_inv,map_zpow,h,
    Pi.neg_apply,zpow_zero,mul_one,zpow_neg,mul_inv_cancel_right,MonoidHom.id_apply]

lemma shear_bijective {i : I} {k : I → ℤ} (h : k i = 0) :
    Function.Bijective (shear i k) := by
  have he := shear_inverse (i := i) (k := -k) (by simp [h])
  rw [neg_neg] at he
  exact ⟨Function.LeftInverse.injective (g := shear i (-k)) (fun g => DFunLike.congr_fun he g),
    fun g => ⟨_,DFunLike.congr_fun (shear_inverse h) g⟩⟩

theorem shear_basis {v : I → G} (hv : Function.Bijective (FreeGroup.lift v))
    {i : I} {k : I → ℤ} (h : k i = 0) :
    Function.Bijective (FreeGroup.lift (fun j => v j * (v i)^k j)) := by
  have he : FreeGroup.lift (fun j => v j * (v i)^k j) = (FreeGroup.lift v).comp (shear i k) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply,shear,FreeGroup.lift_apply_of,map_mul,map_zpow]
  rw [he]
  exact hv.comp (shear_bijective h)

theorem invert_basis {v : I → G} (hv : Function.Bijective (FreeGroup.lift v)) :
    Function.Bijective (FreeGroup.lift (fun j => (v j)⁻¹)) := by
  let a := FreeGroup.lift fun j : I => (FreeGroup.of j)⁻¹
  have hi : a.comp a = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    simp [a]
  have he : FreeGroup.lift (fun j => (v j)⁻¹) = (FreeGroup.lift v).comp a := by
    apply FreeGroup.ext_hom
    intro j
    simp [a]
  rw [he]
  exact hv.comp (Function.Involutive.bijective (f := a) (fun j => DFunLike.congr_fun hi j))

theorem reindex {v : I → G} (hv : Function.Bijective (FreeGroup.lift v))
    (e : J ≃ I) : Function.Bijective (FreeGroup.lift (v ∘ e)) := by
  have he : FreeGroup.lift (v ∘ e) = (FreeGroup.lift v).comp (FreeGroup.map e) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,FreeGroup.map.of,Function.comp_apply]
  rw [he]
  exact hv.comp (FreeGroup.map_bijective e.bijective)

variable {χ : G →* Multiplicative ℤ}

theorem exists_positive {v : I → G} (hv : Function.Bijective (FreeGroup.lift v))
    {u : G} (hu : χ u = .ofAdd 1) :
    ∃ (w : I → G) (i : I), Function.Bijective (FreeGroup.lift w) ∧ 0 < ht χ (w i) := by
  have ex : ∃ i, χ (v i) ≠ 1 := by
    by_contra! hn
    have h := all_of_basis hv.2 χ.ker hn
    have he : u ∈ χ.ker := h.symm ▸ Subgroup.mem_top u
    have eq := (MonoidHom.mem_ker.mp he).symm.trans hu
    exact zero_ne_one (α := ℤ) (congrArg Multiplicative.toAdd eq)
  obtain ⟨i,hi⟩ := ex
  have hn : ht χ (v i) ≠ 0 := fun he => hi (Multiplicative.toAdd.injective he)
  by_cases hp : 0 < ht χ (v i)
  · exact ⟨v,i,hv,hp⟩
  · exact ⟨_,i,invert_basis hv,by rw [ht_inv]; omega⟩

theorem adapted {v : I → G} (hv : Function.Bijective (FreeGroup.lift v))
    {u : G} (hu : χ u = .ofAdd 1) :
    ∃ (w : I → G) (i : I), Function.Bijective (FreeGroup.lift w) ∧
      χ (w i) = .ofAdd 1 ∧ ∀ j, j ≠ i → χ (w j) = 1 := by
  classical
  let P (k : ℕ) := ∃ (w : I → G) (i : I), Function.Bijective (FreeGroup.lift w) ∧
    0 < ht χ (w i) ∧ ht χ (w i) = (k:ℤ)
  have hex : ∃ k, P k := by
    obtain ⟨w,i,hw,hp⟩ := exists_positive hv hu
    exact ⟨(ht χ (w i)).toNat,w,i,hw,hp,by omega⟩
  obtain ⟨w,i,hw,hp,hmin⟩ := Nat.find_spec hex
  let k (j : I) := if j = i then (0:ℤ) else -(ht χ (w j) / ht χ (w i))
  let b (j : I) := w j * (w i)^k j
  have ki : k i = 0 := by simp [k]
  have bi : b i = w i := by simp [b,ki]
  have hb : Function.Bijective (FreeGroup.lift b) := shear_basis hw ki
  have rest (j : I) (hj : j ≠ i) : χ (b j) = 1 := by
    have val : ht χ (b j) = ht χ (w j) % ht χ (w i) := by
      rw [Int.emod_def]
      simp only [b,ht_mul,k,ite_eq_right hj]
      simp only [ht,map_zpow,toAdd_zpow,zsmul_eq_mul,Int.cast_id,neg_mul,sub_eq_add_neg]
      rw [mul_comm]
    have h₁ := Int.emod_nonneg (ht χ (w j)) hp.ne'
    have h₂ := Int.emod_lt_of_pos (ht χ (w j)) hp
    have hh : ht χ (b j) = 0 := by
      by_contra hz
      have mm := Nat.find_min' hex (m := (ht χ (b j)).toNat) ⟨b,j,hb,by omega,by omega⟩
      omega
    exact Multiplicative.toAdd.injective hh
  refine ⟨b,i,hb,?_,rest⟩
  have hZ := all_of_basis hb.2 ((Subgroup.zpowers (χ (b i))).comap χ) (by
    intro j
    rw [Subgroup.mem_comap]
    by_cases hj : j = i
    · rw [hj]; exact Subgroup.mem_zpowers _
    · rw [rest j hj]; exact Subgroup.one_mem _)
  have he : χ u ∈ Subgroup.zpowers (χ (b i)) :=
    show u ∈ (Subgroup.zpowers (χ (b i))).comap χ by rw [hZ]; trivial
  obtain ⟨l,hl⟩ := Subgroup.mem_zpowers_iff.mp he
  rw [bi] at hl ⊢
  have h₁ := congrArg Multiplicative.toAdd (hl.trans hu)
  simp only [toAdd_zpow,zsmul_eq_mul,toAdd_ofAdd] at h₁
  exact Multiplicative.toAdd.injective (Int.eq_one_of_dvd_one hp.le ⟨l,by rw [mul_comm]; exact h₁.symm⟩)

theorem basis [Group.FG G] [IsFreeGroup G] {u : G} (hu : χ u = .ofAdd 1) :
    ∃ (J : Type) (_ : Finite J) (b : Option J → G),
      Function.Bijective (FreeGroup.lift b) ∧ χ (b none) = .ofAdd 1 ∧
        ∀ j, χ (b (some j)) = 1 := by
  classical
  have := finite_basis G
  have hv : Function.Bijective (FreeGroup.lift (IsFreeGroup.of (G := G))) := by
    have he : FreeGroup.lift (IsFreeGroup.of (G := G)) = (IsFreeGroup.mulEquiv G).toMonoidHom := by
      apply FreeGroup.ext_hom
      intro j
      exact FreeGroup.lift_apply_of
    rw [he]
    exact (IsFreeGroup.mulEquiv G).bijective
  obtain ⟨w,i,hw,hi,hr⟩ := adapted hv hu
  exact ⟨{j // j ≠ i},inferInstance,_,reindex hw (Equiv.optionSubtypeNe i),hi,
    fun j => hr _ j.property⟩

end Nielsen
end TwoLink.Algebra
