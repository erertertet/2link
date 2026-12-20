module

public import TwoLink.External.ComplementBundle
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth local orthonormal frames for the Euclidean normal planes

Complete the two columns of a parametrization's differential at one point
to a basis by two fixed vectors. Independence persists nearby.
The last two normalized Gram–Schmidt columns then give a smoothly
varying isometry onto the orthogonal complement of the tangent plane.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Frame

open InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

variable {x : E 2} {A : E 2 →L[ℝ] E 4}

private theorem smooth_gram {f : E 2 → Fin 4 → E 4}
    (hf : ∀ i, ContDiffAt ℝ 1 (fun y => f y i) x)
    (h : LinearIndependent ℝ (f x)) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun y => gramSchmidt ℝ (f y) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have eq (y : E 2) : gramSchmidt ℝ (f y) i =
        f y i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt ℝ (f y) j, f y i⟫ / ‖gramSchmidt ℝ (f y) j‖ ^ 2) •
          gramSchmidt ℝ (f y) j := by
      rw [eq_sub_iff_add_eq]
      simpa using (gramSchmidt_def'' ℝ (f y) i).symm
    simp_rw [eq]
    apply (hf i).sub
    apply ContDiffAt.sum
    intro j hj
    have hj' := ih j (Finset.mem_Iio.mp hj)
    exact (((hj'.inner ℝ (hf i)).div (hj'.norm_sq ℝ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j h)))).smul hj')

theorem smooth_normalized {f : E 2 → Fin 4 → E 4}
    (hf : ∀ i, ContDiffAt ℝ 1 (fun y => f y i) x)
    (h : LinearIndependent ℝ (f x)) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun y => gramSchmidtNormed ℝ (f y) i) x := by
  have hg := smooth_gram hf h i
  have hn := gramSchmidt_ne_zero i h
  exact ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg

abbrev basis := EuclideanSpace.basisFun (Fin 2) ℝ

def columns (A : E 2 →L[ℝ] E 4) (b : Fin 2 → E 4) : Fin 4 → E 4 :=
  Fin.append (fun i => A (basis i)) b

theorem rank_normal (hA : Function.Injective A) :
    Module.finrank ℝ ↥(LinearMap.range A.toLinearMap)ᗮ = 2 := by
  have h := (LinearMap.range A.toLinearMap).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj hA,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at h
  omega

theorem complete (hA : Function.Injective A) :
    ∃ b : Fin 2 → E 4, LinearIndependent ℝ (columns A b) := by
  let K := LinearMap.range A.toLinearMap
  let e : E 2 ≃ₗ[ℝ] ↥Kᗮ := LinearEquiv.ofFinrankEq _ _
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans (rank_normal hA).symm)
  let f := Kᗮ.subtype.comp e.toLinearMap
  let b : Fin 2 → E 4 := f ∘ basis
  refine ⟨b, (linearIndependent_equiv (finSumFinEquiv (m := 2) (n := 2))).mp ?_⟩
  have he : (columns A b ∘ finSumFinEquiv) =
      Sum.elim (A.toLinearMap ∘ basis) (f ∘ basis) := by
    funext i
    cases i with
    | inl i => exact Fin.append_left (fun i => A (basis i)) b i
    | inr i => exact Fin.append_right (fun i => A (basis i)) b i
  rw [he]
  have h := basis.orthonormal.linearIndependent
  apply (h.map' _ (LinearMap.ker_eq_bot.mpr hA)).sum_type
    (h.map' _ (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective)))
  apply Disjoint.mono _ _ K.isCompl_orthogonal.disjoint
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e (basis i)).property

def normalVectors (A : E 2 →L[ℝ] E 4) (b : Fin 2 → E 4) (i : Fin 2) : E 4 :=
  gramSchmidtNormed ℝ (columns A b) (Fin.natAdd 2 i)

def combine (f : Fin 2 → E 4) : E 2 →ₗ[ℝ] E 4 where
  toFun z := ∑ i, z i • f i
  map_add' z w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c z := by simp [smul_smul]

def isometry (f : Fin 2 → E 4) (h : Orthonormal ℝ f) : E 2 →ₗᵢ[ℝ] E 4 :=
  (combine f).isometryOfInner (by
    intro x y
    rw [PiLp.inner_apply x y]
    simpa [combine,Real.inner_apply,mul_comm] using h.inner_sum x.ofLp y.ofLp Finset.univ)

variable {b : Fin 2 → E 4}

def frame (h : LinearIndependent ℝ (columns A b)) : E 2 →ₗᵢ[ℝ] E 4 :=
  isometry (normalVectors A b) (by
    change Orthonormal ℝ (gramSchmidtNormed ℝ (columns A b) ∘ (Fin.natAdd 2 : Fin 2 → Fin 4))
    exact (gramSchmidtNormed_orthonormal h).comp _ (by intro i j hij; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))))

theorem frame_apply (h : LinearIndependent ℝ (columns A b)) (z : E 2) :
    frame h z = ∑ i, z i • normalVectors A b i := rfl

theorem frame_range (hA : Function.Injective A) (h : LinearIndependent ℝ (columns A b)) :
    LinearMap.range (frame h).toLinearMap = (LinearMap.range A.toLinearMap)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨z,rfl⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨u,rfl⟩
    change ⟪frame h z, A u⟫ = 0
    have huv : A u = ∑ j, u j • A (basis j) := by
      simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr] using
        (congrArg A (basis.sum_repr u)).symm
    rw [frame_apply,huv,sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left,inner_sum]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : A (basis j) = columns A b (Fin.castAdd 2 j) :=
      (Fin.append_left (fun i => A (basis i)) b j).symm
    have hji : Fin.castAdd 2 j < Fin.natAdd 2 i := by
      change j.val < 2 + i.val
      omega
    rw [hj,inner_smul_right,normalVectors,gramSchmidtNormed,real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ _ hji,mul_zero,mul_zero]
  · rw [rank_normal hA,LinearMap.finrank_range_of_inj (frame h).injective,
      finrank_euclideanSpace_fin]

variable {f : E 2 → E 4}

theorem columns_smooth (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun y => columns (fderiv ℝ f y) b i) x := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  cases i with
  | inl j =>
    have he (y : E 2) : columns (fderiv ℝ f y) b (finSumFinEquiv (m := 2) (n := 2) (Sum.inl j)) =
        fderiv ℝ f y (basis j) := Fin.append_left (fun i => fderiv ℝ f y (basis i)) b j
    simp_rw [he]
    exact (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  | inr j =>
    have he (y : E 2) : columns (fderiv ℝ f y) b (finSumFinEquiv (m := 2) (n := 2) (Sum.inr j)) = b j :=
      Fin.append_right (fun i => fderiv ℝ f y (basis i)) b j
    simp_rw [he]
    exact contDiffAt_const

theorem independent_near (hf : ContDiffAt ℝ 2 f x)
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) :
    ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (columns (fderiv ℝ f y) b) := by
  have hc : ContinuousAt (fun y => columns (fderiv ℝ f y) b) x :=
    continuousAt_pi.mpr fun i => (columns_smooth hf i).continuousAt
  exact hc.eventually h.eventually

def normalMap (f : E 2 → E 4) (b : Fin 2 → E 4) (p : E 2 × E 2) : E 4 :=
  ∑ i, p.2 i • normalVectors (fderiv ℝ f p.1) b i

theorem normalMap_eq (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) (z : E 2) :
    normalMap f b (x,z) = frame h z := rfl

theorem normalMap_smooth (hf : ContDiffAt ℝ 2 f x)
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) (z : E 2) :
    ContDiffAt ℝ 1 (normalMap f b) (x,z) := by
  unfold normalMap
  apply ContDiffAt.sum
  intro i _
  have hv := smooth_normalized (columns_smooth hf) h (Fin.natAdd 2 i)
  have hv' := hv.comp (x,z) (f := Prod.fst) contDiffAt_fst
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (x,z)
    (f := Prod.snd) contDiffAt_snd).smul hv'

end TwoLink.External.Frame
