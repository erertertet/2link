module

public import TwoLink.External.SingularHZero
public import TwoLink.Basic
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Convex.Contractible

/-!
# Integral homology of spheres

Two punctured sphere charts cover the sphere. Stereographic projection
and radial coordinates give a homotopy equivalence from their overlap
to a sphere one dimension lower. Mayer–Vietoris then gives the degree
shift and an integral generator in top degree.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Set
open Ambient (H)

namespace SphereCharts

variable {n : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def pole (n : ℕ) : Sphere n := Classical.choice
  ((NormedSpace.sphere_nonempty (x := (0 : Space (n+1))) (r := 1)).mpr zero_le_one).coe_sort

def chart (a : Sphere n) : ({a}ᶜ : Set (Sphere n)) ≃ₜ Space n := by
  have : Fact (Module.finrank ℝ (Space (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := (stereographic' n a).toHomeomorphSourceTarget
  rw [stereographic'_source,stereographic'_target] at e
  exact e.trans (Homeomorph.Set.univ _)

def cover (n : ℕ) : Cover (Sphere n) where
  U := {pole n}ᶜ
  V := {((chart (pole n)).symm 0).val}ᶜ
  ou := isOpen_compl_singleton
  ov := isOpen_compl_singleton
  cover x := by
    by_cases h : x = ((chart (pole n)).symm 0).val
    · exact Or.inl (h.symm ▸ ((chart (pole n)).symm 0).property)
    exact Or.inr h

instance left (n : ℕ) : ContractibleSpace (cover n).U := (chart (pole n)).contractibleSpace

instance right (n : ℕ) : ContractibleSpace (cover n).V :=
  (chart ((chart (pole n)).symm 0).val).contractibleSpace

def overlap (n : ℕ) : (cover n).W ≃ₜ ({0}ᶜ : Set (Space n)) :=
  let e := chart (pole n)
  { toFun x := ⟨e ⟨x.val,x.property.1⟩,by
      intro h
      have hz : (⟨x.val,x.property.1⟩ : ({pole n}ᶜ : Set (Sphere n))) = e.symm 0 :=
        e.eq_symm_apply.mpr h
      exact x.property.2 (congrArg Subtype.val hz)⟩
    invFun y := ⟨(e.symm y).val,(e.symm y).property,
      fun h => y.property (e.symm.injective (Subtype.ext h))⟩
    left_inv x := Subtype.ext (congrArg (fun t : ({pole n}ᶜ : Set (Sphere n)) => t.val)
      (e.symm_apply_apply ⟨x.val,x.property.1⟩))
    right_inv y := Subtype.ext (e.apply_symm_apply y.val)
    continuous_toFun := (e.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtypeVal.subtype_mk _ }

def lower (n : ℕ) : ContinuousMap.HomotopyEquiv (cover (n+1)).W (Sphere n) := by
  let R := Set.Ioi (0:ℝ)
  have : ContractibleSpace R :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  let e := (overlap (n+1)).trans (homeomorphUnitSphereProd _)
  let h := (ContractibleSpace.hequiv_unit R).some
  exact (e.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl (Sphere n)).prodCongr h)).trans
    (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

def shift (n k : ℕ) : H (k+2) (Sphere (n+1)) ≃+ H (k+1) (Sphere n) := by
  have : Subsingleton (H (k+2) (cover (n+1)).U) := contractible_homology _ _
  have : Subsingleton (H (k+2) (cover (n+1)).V) := contractible_homology _ _
  have : Subsingleton (H (k+1) (cover (n+1)).U) := contractible_homology _ _
  have : Subsingleton (H (k+1) (cover (n+1)).V) := contractible_homology _ _
  exact (Cover.equiv (n:=k+1) (cover (n+1))).trans (induced _ (lower n))

lemma coord_abs (x : Sphere 0) : |x.val 0| = 1 := by
  have h : ‖x.val‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq] at h
  change Real.sqrt (∑ i : Fin 1, ‖x.val i‖^2) = 1 at h
  rwa [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs] at h

lemma coord_inj (x y : Sphere 0) (h : x.val 0 = y.val 0) : x = y := by
  apply Subtype.ext
  ext i
  exact Subsingleton.elim (0 : Fin 1) i ▸ h

lemma zero_pair (x : Sphere 0) : x = pole 0 ∨ x = -pole 0 := by
  have h := abs_eq_abs.mp ((coord_abs x).trans (coord_abs (pole 0)).symm)
  exact h.imp (coord_inj _ _) (coord_inj _ _)

def first : H 1 (Sphere 1) ≃+ ℤ := by
  have : Finite (Sphere 0) := Set.finite_univ_iff.mp
    (((Set.finite_singleton (-pole 0)).insert (pole 0)).subset (fun x _ => zero_pair x))
  exact (cover 1).firstEquiv (lower 0) (pole 0) (-pole 0)
    (ne_neg_of_mem_unit_sphere ℝ (pole 0)).symm zero_pair

end SphereCharts

def sphereTop : (n : ℕ) → H (n+1) (Sphere (n+1)) ≃+ ℤ
  | 0 => SphereCharts.first
  | n+1 => (SphereCharts.shift (n+1) n).trans (sphereTop n)

/-- A choice of integral orientation on the two-sphere. -/
def orientation₂ : ℤ ≃+ Ambient.H₂ (Sphere 2) := (sphereTop 1).symm

end TwoLink.Singular
