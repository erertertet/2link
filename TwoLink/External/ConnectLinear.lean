module

public import TwoLink.External.FrameRotate
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Interpolation of oriented transverse frames

A positive linear automorphism extends to a diffeomorphism of the
four-disk supported away from its boundary. Taking derivatives
along a line gives a smooth path in the general linear group.
An orientation correction on the three-dimensional level factor
leaves the second normal coordinate fixed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff
open Set Function Metric Filter Polar FrameTube

abbrev Cross := E 3 × ℝ

def twist (σ : E 3 ≃L[ℝ] E 3) : Cross ≃L[ℝ] Cross :=
  σ.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

lemma twist_apply (σ : E 3 ≃L[ℝ] E 3) (z : Cross) : twist σ z = (σ z.1,z.2) := rfl

lemma flip_sign :
    LinearMap.det (twist (ContinuousLinearEquiv.neg ℝ)).toContinuousLinearMap.toLinearMap = -1 := by
  let S : E 3 →ₗ[ℝ] E 3 := (-1 : ℝ) • LinearMap.id
  have he : (twist (ContinuousLinearEquiv.neg ℝ)).toContinuousLinearMap.toLinearMap =
      S.prodMap LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (-x.1,x.2) = ((-1:ℝ) • x.1,x.2)
    simp
  rw [he,LinearMap.det_prodMap]
  unfold S
  rw [LinearMap.det_smul,finrank_euclideanSpace_fin]
  norm_num

lemma positive_path {A : E 4 →L[ℝ] E 4} (ha : 0 < LinearMap.det A.toLinearMap) :
    ∃ Q : ℝ → E 4 →L[ℝ] E 4, ContDiff ℝ ∞ Q ∧ (∀ t, Injective (Q t)) ∧
      Q 0 = ContinuousLinearMap.id ℝ (E 4) ∧ Q 1 = A := by
  have hp : 0 < LinearMap.det (fderiv ℝ A 0).toLinearMap := by rw [A.fderiv];exact ha
  obtain ⟨F,he,hh⟩ := Motion.localize (by norm_num : (0:ℝ) < 1/2)
    univ_mem A.contDiff.contDiffOn hp (by simp [mem_ball])
  let v := axis 3
  have hv : ‖v‖ = 1 := axis_unit 3
  have hu : F.map =ᶠ[𝓝 v] id := by
    have ho : v ∈ (closedBall (0:E 4) (1/2))ᶜ := by
      rw [mem_compl_iff,mem_closedBall_zero_iff,hv]
      norm_num
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ho] with x hx
    exact hh x (fun hz => hx (ball_subset_closedBall hz))
  let Q (t : ℝ) := fderiv ℝ F.map ((1-t) • v)
  refine ⟨Q,?_,fun t => F.derivative _,?_,?_⟩
  · exact (F.smooth.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)
  · unfold Q
    rw [sub_zero,one_smul,hu.fderiv_eq,fderiv_id]
  unfold Q
  rw [sub_self,zero_smul,he.fderiv_eq,A.fderiv]

lemma choose_twist (A B : Cross ≃L[ℝ] E 4) :
    ∃ σ : E 3 ≃L[ℝ] E 3, ∃ S : E 4 →L[ℝ] E 4,
      0 < LinearMap.det S.toLinearMap ∧ ∀ z, S (A z) = B (twist σ z) := by
  let S := (A.symm.trans B).toContinuousLinearMap
  have hh (z : Cross) : S (A z) = B z := by simp [S]
  have hn : LinearMap.det S.toLinearMap ≠ 0 :=
    (Motion.det_ne_zero _).mp (A.symm.trans B).injective
  rcases lt_or_gt_of_ne hn with h | h
  · let σ : E 3 ≃L[ℝ] E 3 := ContinuousLinearEquiv.neg ℝ
    let T := (A.symm.trans ((twist σ).trans A)).toContinuousLinearMap
    have ht : LinearMap.det T.toLinearMap = -1 :=
      (LinearMap.det_conj (twist σ).toContinuousLinearMap.toLinearMap A.toLinearEquiv).trans flip_sign
    refine ⟨σ,S.comp T,?_,fun z => ?_⟩
    · change 0 < LinearMap.det (S.toLinearMap.comp T.toLinearMap)
      rw [LinearMap.det_comp,ht]
      linarith
    change S (A (twist σ (A.symm (A z)))) = _
    rw [A.symm_apply_apply,hh]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,S,h,hh⟩


abbrev Columns := Cross →L[ℝ] E 4 × ℝ

def front (A : Columns) : Cross →L[ℝ] E 4 := (ContinuousLinearMap.fst ℝ _ _).comp A

def toFront (A : Columns) (ha : Injective (front A)) : Cross ≃L[ℝ] E 4 :=
  (LinearEquiv.ofBijective (front A).toLinearMap ⟨ha,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (front A).toLinearMap) (by simp [Cross,Module.finrank_prod,E])).mp ha⟩).toContinuousLinearEquiv

theorem between {A B : Columns} (ha : Injective (front A)) (hb : Injective (front B)) :
    ∃ σ : E 3 ≃L[ℝ] E 3, ∃ Q : ℝ → Columns,
      ContDiff ℝ ∞ Q ∧ (∀ t, Injective (front (Q t))) ∧
      Q 0 = A ∧ ∀ z, Q 1 z = B (twist σ z) := by
  obtain ⟨σ,S,hs,he⟩ := choose_twist (toFront A ha) (toFront B hb)
  obtain ⟨R,hr,hi,h₀,h₁⟩ := positive_path hs
  let a := (ContinuousLinearMap.snd ℝ _ _).comp A
  let b := (ContinuousLinearMap.snd ℝ _ _).comp (B.comp (twist σ).toContinuousLinearMap)
  let Q (t : ℝ) := ((R t).comp (front A)).prod (a + t • (b - a))
  refine ⟨σ,Q,?_,fun t => (hi t).comp ha,?_,fun z => ?_⟩
  · rw [contDiff_clm_apply_iff]
    intro z
    change ContDiff ℝ ∞ (fun t => (R t (front A z),a z + t • (b z - a z)))
    exact (hr.clm_apply contDiff_const).prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  · apply ContinuousLinearMap.ext
    intro z
    change (R 0 (front A z),a z + (0:ℝ) • _) = _
    rw [h₀,zero_smul,add_zero]
    rfl
  change (R 1 (front A z),a z + (1:ℝ) • (b z - a z)) = _
  rw [h₁,one_smul,add_sub_cancel]
  exact Prod.ext (he z) rfl

end TwoLink.External.Meridian.Connect
