module

public import TwoLink.External.ComplementProduct
public import TwoLink.External.CircleSphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth transverse fields for a two-link

Use the circle atlas of the actual stereographic normal planes. Its continuous
orthonormal frames may be approximated to operator norm error less than one.
Such a perturbation still complements the tangent plane at every point.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.SmoothProduct

open Set Filter Topology Function Metric Manifold
open scoped ContDiff Manifold RealInnerProductSpace

variable {m : ℕ} {L : TwoLink m}

abbrev Frame := E 2 →L[ℝ] E 4

def transverse (f : Sphere 2 → E 4) (A : Sphere 2 → Frame) : Prop :=
  ∀ x (v : TangentSpace (𝓡 2) x) (w : E 2),
    mvfderiv (𝓡 2) f x v + A x w = 0 → v = 0 ∧ w = 0

lemma approximate {F : Sphere 2 → Frame} (hc : Continuous F) :
    ∃ A : Sphere 2 → Frame, ContMDiff (𝓡 2) 𝓘(ℝ,Frame) ∞ A ∧
      ∀ x, ‖A x - F x‖ < 1 := by
  let t (x : Sphere 2) := ball (F x) 1
  have ht (x : Sphere 2) : Convex ℝ (t x) := convex_ball _ _
  have hu (x : Sphere 2) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨F x,?_⟩
    filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (F x) one_pos)] with y hy
    exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)
  obtain ⟨A,hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 2) (n := ⊤) ht hu
  exact ⟨A,A.contMDiff,fun x => by simpa only [t,mem_ball,dist_eq_norm] using hA x⟩

lemma stable {f : Sphere 2 → E 4} {F A : Sphere 2 → Frame}
    (hi : ∀ x, Injective (mvfderiv (𝓡 2) f x))
    (hn : ∀ x w, ‖F x w‖ = ‖w‖)
    (ho : ∀ x w, F x w ∈ (LinearMap.range (mvfderiv (𝓡 2) f x).toLinearMap)ᗮ)
    (hA : ∀ x, ‖A x - F x‖ < 1) : transverse f A := by
  intro x v w he
  have hw : w = 0 := by
    by_contra h
    have hp : A x w ∈ LinearMap.range (mvfderiv (𝓡 2) f x).toLinearMap :=
      ⟨-v,by
        change mvfderiv (𝓡 2) f x (-v) = _
        rw [map_neg]
        exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans he)⟩
    have hu := (Submodule.mem_orthogonal _ _).mp (ho x w) _ hp
    have hb := (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr hu
    rw [hn] at hb
    have ht := ((A x - F x).le_opNorm w).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) (hA x))
    change ‖A x w - F x w‖ < ‖w‖ at ht
    nlinarith [norm_nonneg (A x w - F x w),sq_nonneg ‖A x w‖]
  subst w
  rw [map_zero,add_zero] at he
  exact ⟨hi x (he.trans (map_zero _).symm),rfl⟩

open Stereographic

lemma normal (a : L.Complement) :
    ∃ N : NormalTube L, N.plane = Stereographic.plane a := by
  let : MetricSpace (Fin m) := TopologicalSpace.metrizableSpaceMetric _
  have hreg : ∀ p, TubeRadius.Regular (plane a) (position a) p := link_charts a
  obtain ⟨g,hg,h₀⟩ := TubeRadius.regular_global (plane a) (position a)
    (position_cont a) (position_inj a) hreg
  refine ⟨{
    plane := plane a
    localFrame := fun x => (TubeRadius.regular_patch _ _ (hreg x)).1
    chart := (proj a).symm ∘ g
    isOpenEmbedding := (inverse_open a).comp hg
    zero := ?_ },rfl⟩
  intro i x
  change (proj a).symm (g (TubeRadius.zeroSection (plane a) (i,x))) = _
  rw [h₀]
  exact (proj a).left_inv (link_mem a (i,x))

theorem fields [NeZero m] (a : L.Complement) (i : Fin m) :
    ∃ A : Sphere 2 → Frame, ContMDiff (𝓡 2) 𝓘(ℝ,Frame) ∞ A ∧
      transverse (Stereographic.component a i) A := by
  obtain ⟨N,hN⟩ := normal a
  obtain ⟨P,hc,hp⟩ := PlaneFrame.global_frame circleTriviality_four N
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F (x : Sphere 2) : Frame :=
    (P (i,x)).toContinuousLinearMap.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : Continuous F := by
    rw [continuous_clm_apply]
    intro w
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hc (i,x)).eval (continuousAt_const.prodMk continuousAt_id) rfl
      (continuousAt_const (y := e w))
  obtain ⟨A,hA,hd⟩ := approximate hF
  refine ⟨A,hA,stable (inj a i) ?_ ?_ hd⟩
  · intro x w
    exact ((P (i,x)).norm_map (e w)).trans (e.norm_map w)
  · intro x w
    change P (i,x) (e w) ∈ plane a (i,x)
    rw [← hN,← hp]
    exact PlaneFrame.mem _ _

end TwoLink.External.SmoothProduct
