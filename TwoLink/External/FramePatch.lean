module

public import TwoLink.External.FrameBridge
public import TwoLink.External.FramePlus

/-!
# The frame in the replacement patch

Turn the extended matrix into actual tangent vectors using the new
product parametrization. Reverse the last stabilizing direction to
match the sign in the linear interpolation of the polar exchange.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Transition

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Product SurgerySpace

variable {k : ℕ}

def reorder (k : ℕ) : Row k ≃L[ℝ] W 3 2 k where
  toFun w := ((w.2,w.1.2),w.1.1)
  invFun w := ((w.2,w.1.2),w.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def reverseLast (D : Type) [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] :
    (D × ℝ) ≃L[ℝ] (D × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ D).prodCongr (ContinuousLinearEquiv.neg ℝ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  {j : New → Y} (hj : IsSmoothEmbedding (I 3 2) (𝓡 5) ∞ j)

def columns (z : New) (k : ℕ) : Row k ≃L[ℝ] Fiber (j z) k :=
  ((reorder k).trans (basisEquiv rfl hj z k)).trans (reverseLast _)

lemma columns_apply (z : New) (a : E 2) (b : E k) (c : E 4) :
    columns hj z k ((a,b),c) = ((derivative j z (c,a),b),-radius z.1 c) := by
  change reverseLast _ (basisEquiv rfl hj z k ((c,b),a)) = _
  rw [basisEquiv_apply]
  rfl

variable [IsManifold (𝓡 5) ∞ Y]

lemma columns_smooth {z : New} {p : Y} (hp : j z ∈ (chart p).source) (k : ℕ) :
    ContMDiffAt (I 3 2) 𝓘(ℝ,Row k →L[ℝ] Target k) ∞
      (fun y => (coordinates p (j y) k).comp (columns hj y k).toContinuousLinearMap) z := by
  have h := (basis_smooth hj.contMDiff hp k).clm_comp
    (contMDiffAt_const (c := (reorder k).toContinuousLinearMap))
  have h' := (contMDiffAt_const (c := (reverseLast (E 5 × E k)).toContinuousLinearMap)).clm_comp h
  apply h'.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  apply ContinuousLinearMap.ext
  rintro ⟨⟨a,b⟩,c⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,columns_apply]
  rfl

variable {M : New → MatrixSpace k} (hs : ContMDiff (I 3 2) 𝓘(ℝ,MatrixSpace k) ∞ M)
    (hi : ∀ z, (M z).IsInvertible)

def patchFrame : Plus (I 3 2) j k where
  basis z := (asEquiv (hi z).inverse).trans (columns hj z k)
  smooth p z hz := by
    have h := (hi z).contDiffAt_map_inverse.contMDiffAt.comp z (hs z)
    exact (columns_smooth hj hz k).clm_comp h

lemma patch_apply (z : New) (w : FrameSpace k) :
    (patchFrame hj hs hi).basis z w = columns hj z k ((M z).inverse w) := rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
    {e : Old → X} {u : Y → X} {z : New}

def transport (u : Y → X) (y : Y) (k : ℕ) : Fiber y k →L[ℝ] Fiber (u y) k :=
  ((mfderiv (𝓡 5) (𝓡 5) u y).prodMap (ContinuousLinearMap.id ℝ (E k))).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

omit [IsManifold (𝓡 5) ∞ Y] in
include hj in
lemma derivative_exchange (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (hc : ∀ y : New, y.2 ≠ 0 → u (j y) = e (SurgerySpace.flip y))
    (hz : z.2 ≠ 0) (hu : ContMDiffAt (𝓡 5) (𝓡 5) ∞ u (j z)) (a : E 2) (c : E 4) :
    mfderiv (𝓡 5) (𝓡 5) u (j z) (derivative j z (c,a)) =
      derivative e (SurgerySpace.flip z) (alpha z a c,beta z a c) := by
  have hh : u ∘ j =ᶠ[𝓝 z] e ∘ SurgerySpace.flip := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hz)] with y hy
    exact hc y hy
  have hd := DFunLike.congr_fun
    (hh.mfderiv_eq (I := I 3 2) (I' := 𝓡 5)) (vector z (c,a))
  rw [mfderiv_comp_apply z (hu.mdifferentiableAt (by simp))
    ((hj.contMDiff z).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,mfderiv_comp_apply z ((he _).mdifferentiableAt (by simp))
      ((flip_smooth hz).mdifferentiableAt (by simp)),flip_vector hz] at hd
  exact hd

omit [IsManifold (𝓡 5) ∞ Y] in
lemma columns_transfer (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (hc : ∀ y : New, y.2 ≠ 0 → u (j y) = e (SurgerySpace.flip y))
    (hz : z.2 ≠ 0) (hu : ContMDiffAt (𝓡 5) (𝓡 5) ∞ u (j z)) (w : Row k) :
    transport u (j z) k (columns hj z k w) =
      basis e k (SurgerySpace.flip z) (turn k z w) := by
  obtain ⟨⟨a,b⟩,c⟩ := w
  rw [columns_apply,turn_apply hz]
  exact Prod.ext (Prod.ext (derivative_exchange hj he hc hz hu a c) rfl)
    (alpha_radius z a c).symm

lemma patch_transfer (R : Stable (I 1 4) e k) (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (hc : ∀ y : New, y.2 ≠ 0 → u (j y) = e (SurgerySpace.flip y))
    (hz : z.2 ≠ 0) (hu : ContMDiffAt (𝓡 5) (𝓡 5) ∞ u (j z))
    (hm : M z = (matrix R (SurgerySpace.flip z)).comp (turn k z))
    (w : FrameSpace k) :
    transport u (j z) k ((patchFrame hj hs hi).basis z w) =
      (Plus.ofStable R).basis (SurgerySpace.flip z) w := by
  rw [patch_apply,columns_transfer hj he hc hz hu]
  let a := (M z).inverse w
  let p := SurgerySpace.flip z
  let d := basis e k p (turn k z a)
  have hw : w = M z a := (hi z).inverse_apply_eq.mp rfl
  rw [hm] at hw
  have hw' : w = ((R.basis p).symm d.1,d.2) := hw
  change d = (Plus.ofStable R).basis p w
  rw [hw']
  exact Prod.ext ((R.basis p).apply_symm_apply _).symm rfl

lemma stable_transfer (R : Stable (I 1 4) e k) (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (hc : ∀ y : New, y.2 ≠ 0 → u (j y) = e (SurgerySpace.flip y))
    (hz : z.2 ≠ 0) (hu : ContMDiffAt (𝓡 5) (𝓡 5) ∞ u (j z))
    (hm : M z = (matrix R (SurgerySpace.flip z)).comp (turn k z))
    (w : E (5+(k+1))) :
    ((mfderiv (𝓡 5) (𝓡 5) u (j z)).prodMap (ContinuousLinearMap.id ℝ (E (k+1))))
        ((patchFrame hj hs hi).stable.basis z w) =
      (Plus.ofStable R).stable.basis (SurgerySpace.flip z) w := by
  have h := patch_transfer hj hs hi R he hc hz hu hm ((Polar.stack (5+k)).symm w)
  exact congrArg (Plus.pack (TangentSpace (𝓡 5) (u (j z))) k) h

end TwoLink.External.FrameTube.Transition
