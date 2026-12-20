module

public import TwoLink.External.PunctureCenter
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Angular coordinates of the filling disks

A perspective view identifies an open half-space with a product of a
four-dimensional angular plane and a positive depth. Around the image
of each disk center there are no other sheets of the projection.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric

variable {m : ℕ} {L : TwoLink m} {D : SliceDisks L}

/-- A choice of affine coordinates in the hyperplane of height one. -/
structure Perspective (D : SliceDisks L) extends View D where
  J : (E 4 × ℝ) ≃L[ℝ] E 5
  height : ∀ u, h (J u) = u.2

lemma exists_perspective (D : SliceDisks L) (hm : 2 ≤ m) : Nonempty (Perspective D) := by
  obtain ⟨P⟩ := exists_view D hm
  let i : Fin m := ⟨0,by omega⟩
  have hn : P.h.toLinearMap ≠ 0 := by
    intro he
    have hp := P.pos i 0 zero_mem
    change 0 < P.h.toLinearMap _ at hp
    rw [he] at hp
    exact lt_irrefl _ hp
  have hs := LinearMap.surjective_iff_ne_zero.mpr hn
  obtain ⟨w,hw⟩ := hs 1
  change P.h w = 1 at hw
  let K := P.h.toLinearMap.ker
  have he : Module.finrank ℝ (E 4) = Module.finrank ℝ K := by
    have e := P.h.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_euclideanSpace_fin] at e
    simp only [finrank_top,Module.finrank_self] at e
    unfold K
    rw [finrank_euclideanSpace_fin]
    omega
  let A : E 4 ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq he
  let J := (K.subtypeL.comp A.toContinuousLinearMap).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight w)
  have hj (u) : P.h (J u) = u.2 := by
    change P.h ((A u.1).val + u.2 • w) = _
    rw [map_add,map_smul,show P.h (A u.1).val = 0 from (A u.1).property,hw]
    simp
  have hi : Injective J := by
    rintro ⟨u,t⟩ ⟨v,s⟩ h
    have ht : t = s := (hj (u,t)).symm.trans ((congrArg P.h h).trans (hj (v,s)))
    subst s
    change (A u).val + t • w = (A v).val + t • w at h
    rw [A.injective (Subtype.ext (add_right_cancel h))]
  have hsurj : Surjective J := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := J.toLinearMap) ?_).mp hi
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self,
      finrank_euclideanSpace_fin]
  exact ⟨⟨P,(LinearEquiv.ofBijective J.toLinearMap ⟨hi,hsurj⟩).toContinuousLinearEquiv,hj⟩⟩

namespace Perspective

variable (P : Perspective D)

def depth (i : Fin m) (x : E 3) := P.h (D.disk i x - P.p)

def angle (y : E 5) := (P.h (y - P.p))⁻¹ • (P.J.symm (y - P.p)).1

def dir (i : Fin m) (x : E 3) := P.angle (D.disk i x)

def point (u : E 4) (d : ℝ) := P.p + d • P.J (u,1)

lemma height_point (u : E 4) (d : ℝ) : P.h (P.point u d - P.p) = d := by
  rw [point,add_sub_cancel_left,map_smul,P.height]
  simp

lemma angle_point (u : E 4) {d : ℝ} (hd : d ≠ 0) : P.angle (P.point u d) = u := by
  rw [angle,P.height_point,point,add_sub_cancel_left,map_smul,
    P.J.symm_apply_apply,Prod.smul_fst,inv_smul_smul₀ hd]

lemma reconstruct (i : Fin m) {x} (hx : x ∈ sourceBall) :
    P.point (P.dir i x) (P.depth i x) = D.disk i x := by
  unfold point dir angle depth
  rw [← map_smul]
  have he : (P.J.symm (D.disk i x - P.p)).2 = P.h (D.disk i x - P.p) := by
    rw [← P.height,P.J.apply_symm_apply]
  rw [Prod.smul_mk,smul_inv_smul₀ (P.pos i x hx).ne',smul_eq_mul,mul_one,← he,
    Prod.mk.eta,P.J.apply_symm_apply,add_sub_cancel]

lemma depth_smooth (i : Fin m) {x} (hx : x ∈ sourceBall) :
    ContDiffAt ℝ ∞ (P.depth i) x :=
  P.h.contDiff.contDiffAt.comp x ((D.smooth i x hx).sub contDiffAt_const)

lemma angle_smooth {y} (hy : P.h (y - P.p) ≠ 0) : ContDiffAt ℝ ∞ P.angle y := by
  unfold angle
  have h : ContDiffAt ℝ ∞ (fun z => z - P.p) y := by fun_prop
  exact ((P.h.contDiff.contDiffAt.comp y h).inv hy).smul
    (P.J.symm.contDiff.contDiffAt.comp y h).fst

lemma dir_smooth (i : Fin m) {x} (hx : x ∈ sourceBall) :
    ContDiffAt ℝ ∞ (P.dir i) x :=
  (P.angle_smooth (P.pos i x hx).ne').comp x (D.smooth i x hx)


theorem center_unique {i j : Fin m} {x : E 3} (hx : x ∈ sourceBall)
    (he : P.dir j x = P.dir i 0) : j = i ∧ x = 0 := by
  have hi := P.reconstruct i zero_mem
  have hj := P.reconstruct j hx
  rw [he] at hj
  by_cases h : P.depth j x = P.depth i 0
  · rw [h] at hj
    exact disk_inj D hx zero_mem (hj.symm.trans hi)
  exfalso
  apply P.outside
  let t := -P.depth i 0 / (P.depth j x - P.depth i 0)
  refine mem_iUnion.mpr ⟨i,Or.inr (mem_iUnion.mpr ⟨j,(x,t),⟨hx,mem_univ _⟩,?_⟩)⟩
  change D.disk i 0 + t • (D.disk j x - D.disk i 0) = _
  rw [← hi,← hj,point,point,add_sub_add_left_eq_sub,← sub_smul,smul_smul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr h),neg_smul,add_neg_cancel_right]

theorem distinct : Injective (fun i => P.dir i 0) :=
  fun _ _ h => (P.center_unique zero_mem h).1

theorem regular (i : Fin m) : Injective (fderiv ℝ (P.dir i) 0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let A := fderiv ℝ (D.disk i) 0
  let d := fderiv ℝ (P.depth i) 0 v
  have he : A v = d • P.J (P.dir i 0,1) := by
    have h₁ := ((P.dir_smooth i zero_mem).differentiableAt (by simp)).hasFDerivAt
    have h₂ := ((P.depth_smooth i zero_mem).differentiableAt (by simp)).hasFDerivAt
    have h₃ := P.J.hasFDerivAt.comp 0 (h₁.prodMk (hasFDerivAt_const (1 : ℝ) 0))
    have hd := (h₂.smul h₃).const_add P.p
    have hd' := hd.congr_of_eventuallyEq (f₁ := D.disk i)
      (show ∀ᶠ x in 𝓝 (0 : E 3), D.disk i x = P.point (P.dir i x) (P.depth i x) from
        Filter.Eventually.mono (closedBall_mem_nhds _ zero_lt_one) fun _ hx => (P.reconstruct i hx).symm)
    unfold A d
    rw [hd'.fderiv]
    simp [hv]
  by_cases hz : d = 0
  · rw [hz,zero_smul] at he
    exact D.immersion i 0 zero_mem (he.trans (map_zero A).symm)
  exfalso
  apply P.outside
  refine mem_iUnion.mpr ⟨i,Or.inl ⟨(-P.depth i 0 / d) • v,?_⟩⟩
  change D.disk i 0 + A _ = _
  rw [map_smul,he,smul_smul,div_mul_cancel₀ _ hz,← P.reconstruct i zero_mem,
    point,neg_smul,add_neg_cancel_right]

theorem separate {U : Set (E 3)} (hu : IsOpen U) (hz : 0 ∈ U) (i : Fin m) :
    ∀ᶠ u in 𝓝 (P.dir i 0), ∀ j, ∀ x ∈ sourceBall, P.dir j x = u → j = i ∧ x ∈ U := by
  let K (j : Fin m) := sourceBall \ {x | j = i ∧ x ∈ U}
  let T := ⋃ j, P.dir j '' K j
  have hc : IsCompact T := by
    refine isCompact_iUnion fun j => IsCompact.image_of_continuousOn ?_
      (fun x hx => (P.dir_smooth j hx.1).continuousAt.continuousWithinAt)
    refine (isCompact_closedBall _ _).diff ?_
    by_cases he : j = i
    · simpa [he] using hu
    · simp [he]
  have hn : P.dir i 0 ∉ T := by
    intro h
    obtain ⟨j,x,hx,he⟩ := mem_iUnion.mp h
    obtain ⟨rfl,rfl⟩ := P.center_unique hx.1 he
    exact hx.2 ⟨rfl,hz⟩
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with u hu' j x hx he
  by_contra h
  exact hu' (mem_iUnion.mpr ⟨j,x,⟨hx,h⟩,he⟩)

end Perspective

end TwoLink.External.Puncture
