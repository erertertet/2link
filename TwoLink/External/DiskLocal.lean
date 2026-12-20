module

public import TwoLink.External.DiskLinear
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Local extension and finite point configurations

Conjugating the disk extension theorem by homotheties produces a
diffeomorphism supported in any specified ball. This also moves a single
point through the complement of finitely many protected points.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open scoped ContDiff Topology
open Function Set Filter Metric

/-- A smooth automorphism of Euclidean space. -/
structure Motion (n : ℕ) where
  map : E n ≃ E n
  smooth : ContDiff ℝ ∞ map
  inverse : ContDiff ℝ ∞ map.symm

namespace Motion

variable {n : ℕ}

def identity : Motion n where
  map := Equiv.refl _
  smooth := contDiff_id
  inverse := contDiff_id

def symm (A : Motion n) : Motion n where
  map := A.map.symm
  smooth := A.inverse
  inverse := A.smooth

def trans (A B : Motion n) : Motion n where
  map := A.map.trans B.map
  smooth := B.smooth.comp A.smooth
  inverse := A.inverse.comp B.inverse

lemma derivative (A : Motion n) (x : E n) : Injective (fderiv ℝ A.map x) := by
  intro v w he
  have h := congrArg (fderiv ℝ A.map.symm (A.map x)) he
  change ((fderiv ℝ A.map.symm (A.map x)).comp (fderiv ℝ A.map x)) v =
    ((fderiv ℝ A.map.symm (A.map x)).comp (fderiv ℝ A.map x)) w at h
  rw [← fderiv_comp x (A.inverse.differentiable (by simp) _)
    (A.smooth.differentiable (by simp) _),A.map.symm_comp_self,fderiv_id] at h
  exact h

def dilation (c : E n) (r : ℝ) (hr : 0 < r) : Motion n where
  map :=
    { toFun := fun z => c + r • z
      invFun := fun y => r⁻¹ • (y - c)
      left_inv := fun _ => by dsimp; rw [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
      right_inv := fun _ => by dsimp; rw [smul_inv_smul₀ hr.ne',add_sub_cancel] }
  smooth := by change ContDiff ℝ ∞ (fun z => c + r • z); fun_prop
  inverse := by change ContDiff ℝ ∞ (fun y => r⁻¹ • (y - c)); fun_prop

lemma det_ne_zero (A : E n →L[ℝ] E n) :
    Injective A ↔ LinearMap.det A.toLinearMap ≠ 0 := by
  change Injective A.toLinearMap ↔ _
  rw [← LinearMap.ker_eq_bot,← LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

variable [NeZero n] [Nontrivial (Fin n)]

/-- Extend a germ into a ball, matching the identity outside the ball.
The image of the base point may move anywhere inside. -/
theorem localize {f : E n → E n} {c : E n} {r : ℝ} (hr : 0 < r)
    {U : Set (E n)} (hu : U ∈ 𝓝 c) (hf : ContDiffOn ℝ ∞ f U)
    (hp : 0 < LinearMap.det (fderiv ℝ f c).toLinearMap) (hb : f c ∈ ball c r) :
    ∃ F : Motion n, F.map =ᶠ[𝓝 c] f ∧ ∀ x ∉ ball c r, F.map x = x := by
  let T := dilation c r hr
  have tz : T.map 0 = c := by change c + r • 0 = c; simp
  have th (y : E n) : T.map.symm y ∈ ball 0 1 ↔ y ∈ ball c r := by
    change r⁻¹ • (y - c) ∈ ball (0 : E n) 1 ↔ _
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
      inv_mul_lt_iff₀ hr,mul_one,mem_ball,dist_eq_norm]
  let g := T.map.symm ∘ f ∘ T.map
  have hd : fderiv ℝ g 0 = fderiv ℝ f c := by
    have h₁ : HasFDerivAt T.map (r • ContinuousLinearMap.id ℝ (E n)) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : E n)).const_smul r).const_add c
    have h₂ : HasFDerivAt T.map.symm (r⁻¹ • ContinuousLinearMap.id ℝ (E n)) (f (T.map 0)) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (f (T.map 0))).sub_const c).const_smul r⁻¹
    have h₃ : HasFDerivAt f (fderiv ℝ f c) (T.map 0) := by
      rw [tz]
      exact ((hf.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ g 0 = _ from (h₂.comp 0 (h₃.comp 0 h₁)).fderiv]
    ext v : 1
    change r⁻¹ • fderiv ℝ f c (r • v) = _
    rw [map_smul,inv_smul_smul₀ hr.ne']
  have he : Disk.Extends g := by
    have h₁ := T.smooth.continuous.continuousAt (x := 0)
    obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (h₁.preimage_mem_nhds (t := U) (by rw [tz]; exact hu))
    refine Disk.from_linear ha
      (T.inverse.comp_contDiffOn (hf.comp T.smooth.contDiffOn hsub)) ?_ ?_ ?_
    · exact (th (f (T.map 0))).mpr (by rw [tz]; exact hb)
    · rw [hd]
      exact (det_ne_zero _).mpr hp.ne'
    · rw [hd]
      exact Disk.linear_extends _ hp
  obtain ⟨A,hA⟩ := he
  let M : Motion n := ⟨A.map,A.smooth,A.inverse⟩
  refine ⟨(T.symm.trans M).trans T,?_,?_⟩
  · have ht := T.inverse.continuous.continuousAt (x := c) |>.tendsto
    rw [show T.map.symm c = 0 by rw [← tz,T.map.symm_apply_apply]] at ht
    filter_upwards [ht.eventually hA] with y hy
    change T.map (A.map (id (T.map.symm y))) = f y
    rw [hy]
    simp [g]
  · intro y hy
    obtain ⟨a,ha,hfix⟩ := A.fixed
    have h : 1 ≤ ‖T.map.symm y‖ := by
      simpa [mem_ball] using mt (th y).mp hy
    change T.map (A.map (T.map.symm y)) = y
    rw [hfix _ (ha.le.trans h),T.map.apply_symm_apply]


/-- Match one germ while fixing neighborhoods of the entire protected set. -/
theorem fix_others {s : Set (E n)} (hs : IsClosed s)
    {c : E n} (hc : c ∉ s) {f : E n → E n} (hfc : f c = c)
    {U : Set (E n)} (hu : U ∈ 𝓝 c) (hf : ContDiffOn ℝ ∞ f U)
    (hp : 0 < LinearMap.det (fderiv ℝ f c).toLinearMap) :
    ∃ F : Motion n, F.map =ᶠ[𝓝 c] f ∧ ∀ x ∈ s, F.map =ᶠ[𝓝 x] id := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.isOpen_compl.mem_nhds hc)
  obtain ⟨F,hF,hfix⟩ := localize hr hu hf hp (by rw [hfc]; exact mem_ball_self hr)
  refine ⟨F,hF,fun x hx => ?_⟩
  have hn : x ∉ closedBall c r := fun h => hsub h hx
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with y hy
  exact hfix y fun h => hy (ball_subset_closedBall h)

def Moves (s : Set (E n)) (x y : E n) : Prop :=
  ∃ A : Motion n, A.map x = y ∧ ∀ z ∈ s, A.map =ᶠ[𝓝 z] id

omit [NeZero n] [Nontrivial (Fin n)] in
lemma Moves.trans {s : Set (E n)} {x y z} (h : Moves s x y) (k : Moves s y z) : Moves s x z := by
  obtain ⟨A,hA,hfix⟩ := h
  obtain ⟨B,hB,hfix'⟩ := k
  refine ⟨A.trans B,(congrArg B.map hA).trans hB,fun u hu => ?_⟩
  filter_upwards [hfix u hu,hfix' u hu] with v hv hv'
  exact (congrArg B.map hv).trans hv'

omit [NeZero n] [Nontrivial (Fin n)] in
lemma Moves.symm {s : Set (E n)} {x y} (h : Moves s x y) : Moves s y x := by
  obtain ⟨A,hA,hfix⟩ := h
  refine ⟨A.symm,A.map.symm_apply_eq.mpr hA.symm,fun u hu => ?_⟩
  filter_upwards [hfix u hu] with v hv
  exact A.map.symm_apply_eq.mpr hv.symm

theorem move {s : Set (E n)} (hs : s.Finite) {x y : E n} (hx : x ∉ s) (hy : y ∉ s) :
    Moves s x y := by
  have hrank : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by simpa using Fintype.one_lt_card (α := Fin n))
  have hc := (hs.countable.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  refine hc.induction₂ (Moves s) ?_ (fun _ _ _ _ _ _ h k => h.trans k)
    (fun _ _ _ _ h => h.symm) hx hy
  intro c hc
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.isClosed.isOpen_compl.mem_nhds hc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)] with y hy
  let f (z : E n) := z + (y - c)
  have hf : f c = y := add_sub_cancel _ _
  have hd : 0 < LinearMap.det (fderiv ℝ f c).toLinearMap := by
    rw [show fderiv ℝ f c = _ from ((hasFDerivAt_id c).add_const (y-c)).fderiv]
    exact show 0 < LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n) by simp
  obtain ⟨A,hA,hfix⟩ := localize hr univ_mem (by unfold f; fun_prop) hd (hf ▸ hy)
  refine ⟨A,hA.eq_of_nhds.trans hf,fun z hz => ?_⟩
  have hn : z ∉ closedBall c r := fun h => hsub h hz
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with w hw
  exact hfix w fun h => hw (ball_subset_closedBall h)

theorem match_points {ι : Type} [Fintype ι] {x y : ι → E n}
    (hx : Injective x) (hy : Injective y) : ∃ A : Motion n, ∀ i, A.map (x i) = y i := by
  classical
  suffices ∀ I : Finset ι, ∃ A : Motion n, ∀ i ∈ I, A.map (x i) = y i by simpa using this .univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨identity,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A,hA⟩ := ih
    have h₁ : A.map (x i) ∉ y '' (I : Set ι) := by
      rintro ⟨j,hj,he⟩
      exact hi (hx (A.map.injective ((hA j hj).trans he)) ▸ hj)
    have h₂ : y i ∉ y '' (I : Set ι) := by
      rintro ⟨j,hj,he⟩
      exact hi (hy he ▸ hj)
    obtain ⟨B,hB,hfix⟩ := move (I.finite_toSet.image y) h₁ h₂
    refine ⟨A.trans B,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hB
    · exact (congrArg B.map (hA j hj)).trans (hfix _ ⟨j,hj,rfl⟩).eq_of_nhds

end Motion

end TwoLink.External.Polar
