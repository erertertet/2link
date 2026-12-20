module

public import TwoLink.External.EngulfShift
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Localizing displacement fields by a cutoff on the target

The equation y = x + b(y) d admits a unique solution for small d. Crucially,
at a zero derivative of x ↦ y, differentiation freezes the cutoff b(y). This
allows reuse of the kernel test with a constant coefficient.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Function
open scoped ContDiff

structure Cutoff (R : ℝ) where
  b : E 5 → ℝ
  smooth : ContDiff ℝ ∞ b
  nonneg : ∀ x, 0 ≤ b x
  bound : ∀ x, b x ≤ 1
  inner : ∀ x, ‖x‖ ≤ R + 1 → b x = 1
  outer : ∀ x, R + 2 ≤ ‖x‖ → b x = 0
  C : ℝ
  pos : 0 < C
  grad : ∀ x, ‖fderiv ℝ b x‖ ≤ C

theorem exists_cutoff (R : ℝ) (hR : 0 < R) : Nonempty (Cutoff R) := by
  let f : ContDiffBump (0:E 5) := ⟨R+1,R+2,by positivity,by linarith⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨M,hM⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  exact ⟨⟨f,hf,fun _ => f.nonneg,fun _ => f.le_one,
    fun _ h => f.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right]),
    fun _ h => f.zero_of_le_dist (by rwa [dist_zero_right]),
    max M 1,zero_lt_one.trans_le (le_max_right _ _),fun x => (hM x).trans (le_max_left _ _)⟩⟩

namespace Cutoff

variable {R : ℝ} (b : Cutoff R) {x d y : E 5}

lemma contraction (x : E 5) (hd : b.C * ‖d‖ < 1) :
    ContractingWith ⟨b.C * ‖d‖,mul_nonneg b.pos.le (norm_nonneg _)⟩
      (fun y => x + b.b y • d) := by
  refine ⟨hd,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro z w
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => b.smooth.differentiable (by simp) a) (fun a _ => b.grad a)
    convex_univ (mem_univ w) (mem_univ z)
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq
    (mul_right_comm _ _ _)

def solve (p : E 5 × E 5) : E 5 :=
  if hd : b.C * ‖p.2‖ < 1 then ContractingWith.fixedPoint _ (b.contraction p.1 hd) else p.1

lemma equation (x : E 5) (hd : b.C * ‖d‖ < 1) :
    x + b.b (b.solve (x,d)) • d = b.solve (x,d) := by
  rw [solve,dite_eq_left hd]
  exact (b.contraction x hd).fixedPoint_isFixedPt

lemma unique (hd : b.C * ‖d‖ < 1) (he : x + b.b y • d = y) :
    y = b.solve (x,d) := by
  rw [solve,dite_eq_left hd]
  exact (b.contraction x hd).fixedPoint_unique he

def residual (p : (E 5 × E 5) × E 5) : E 5 := p.2 - (p.1.1 + b.b p.2 • p.1.2)

lemma residual_smooth : ContDiff ℝ ∞ b.residual :=
  contDiff_snd.sub ((contDiff_fst.comp contDiff_fst).add
    ((b.smooth.comp contDiff_snd).smul (contDiff_snd.comp contDiff_fst)))

lemma residual_regular (x y : E 5) (hd : b.C * ‖d‖ < 1) :
    ((fderiv ℝ b.residual ((x,d),y)).comp
      (ContinuousLinearMap.inr ℝ (E 5 × E 5) (E 5))).IsInvertible := by
  let L := (fderiv ℝ b.residual ((x,d),y)).comp (ContinuousLinearMap.inr ℝ (E 5 × E 5) (E 5))
  have hf : HasFDerivAt (fun z => ((x,d),z)) (ContinuousLinearMap.inr ℝ (E 5 × E 5) (E 5)) y :=
    (hasFDerivAt_const (x,d) y).prodMk (hasFDerivAt_id y)
  have hg := (b.residual_smooth.differentiable (by simp) _).hasFDerivAt.comp y hf
  have hh := (hasFDerivAt_id (𝕜 := ℝ) y).sub
    (((b.smooth.differentiable (by simp) y).hasFDerivAt.smul_const d).const_add x)
  have he : L = ContinuousLinearMap.id ℝ (E 5) - (fderiv ℝ b.b y).smulRight d := hg.unique hh
  have hi : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [he] at hv
    change v - fderiv ℝ b.b y v • d = 0 at hv
    have hu := congrArg norm (sub_eq_zero.mp hv)
    rw [norm_smul] at hu
    by_contra hn
    have h₁ := (fderiv ℝ b.b y).le_opNorm v
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (b.grad y) (norm_nonneg _))
    have h₃ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg d)
    rw [← hu,mul_right_comm] at h₃
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hd).not_ge h₃
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

lemma solve_smooth (x : E 5) (hd : b.C * ‖d‖ < 1) :
    ContDiffAt ℝ ∞ b.solve (x,d) := by
  let z := b.solve (x,d)
  have hf := b.residual_smooth.contDiffAt (x := ((x,d),z))
  have hi := b.residual_regular x z hd
  have hz : b.residual ((x,d),z) = 0 := sub_eq_zero.mpr (b.equation x hd).symm
  have hu : ∀ᶠ p : E 5 × E 5 in 𝓝 (x,d), b.C * ‖p.2‖ < 1 :=
    (isOpen_lt (continuous_const.mul continuous_snd.norm) continuous_const).mem_nhds hd
  apply (hf.contDiffAt_implicitFunction (by simp) hi).congr_of_eventuallyEq
  filter_upwards [hu,hf.eventually_apply_implicitFunction (by simp) hi] with p hp he
  rw [hz] at he
  exact (b.unique hp (sub_eq_zero.mp he).symm).symm

def applyField (D : E 5 → E 5) (x : E 5) : E 5 := b.solve (x,D x)

lemma kernel {D : E 5 → E 5} (hs : ∀ u, b.C * ‖D u‖ < 1)
    (hD : ContDiffAt ℝ ∞ D x) {v : E 5} (he : fderiv ℝ (b.applyField D) x v = 0) :
    v + b.b (b.applyField D x) • fderiv ℝ D x v = 0 := by
  let f := b.applyField D
  have hf : ContDiffAt ℝ ∞ f x :=
    (b.solve_smooth x (hs x)).comp x (contDiffAt_id.prodMk hD)
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  have hm := ((b.smooth.differentiable (by simp) _).hasFDerivAt.comp x h).smul
    (hD.differentiableAt (by simp)).hasFDerivAt
  have hn := (hasFDerivAt_id x).add hm
  have heq : id + (b.b ∘ f) • D = f := funext (fun u => b.equation u (hs u))
  rw [heq] at hn
  have ht := congrArg (fun L : E 5 →L[ℝ] E 5 => L v) (hn.unique h)
  change fderiv ℝ f x v = 0 at he
  change v + (b.b (f x) • fderiv ℝ D x v +
    fderiv ℝ b.b (f x) (fderiv ℝ f x v) • D x) = fderiv ℝ f x v at ht
  rwa [he,map_zero,zero_smul,add_zero] at ht

end Cutoff

end TwoLink.External.Engulf
