module

public import TwoLink.External.EngulfWall
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Grid compression in five dimensions

The reciprocal scale moves at least three coordinates to half-integers
whenever the source lies off the dual grid. The derivative of every partial
move is nonsingular. This holds even with the regularization turned off.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Filter Topology Function
open scoped ContDiff

def radii (x : E 5) : Fin 5 → ℝ := fun i => wall (x i)

def lattice (b : ℝ) : Set (E 5) :=
  {x | ∃ s : Triple, ∀ i ∈ s.val, ∃ n : ℤ, x i = (n:ℝ) + b}

def shift (ε : ℝ) (x : E 5) : E 5 :=
  WithLp.toLp 2 (fun i => drift (x i) (scale ε (radii x)))

variable {ε a : ℝ} {x : E 5}

lemma shift_apply (ε : ℝ) (x : E 5) (i : Fin 5) :
    shift ε x i = drift (x i) (scale ε (radii x)) := rfl

lemma radii_nonneg (x : E 5) (i : Fin 5) : 0 ≤ radii x i := wall_nonneg _

lemma regular_iff (x : E 5) : Valid 0 (radii x) ↔ x ∉ lattice 0 := by
  rw [valid_zero (radii_nonneg x)]
  simp only [lattice,mem_ofPred_eq,radii,wall_zero,add_zero]
  simp_rw [eq_comm (a := (x _))]

lemma shift_limit (h : x ∉ lattice 0) : x + shift 0 x ∈ lattice (1/2) := by
  obtain ⟨s,hs⟩ := saturates ((regular_iff _).mpr h)
  exact ⟨s,fun i hi => ⟨⌊x i⌋,drift_gate _ _ (hs i hi)⟩⟩

lemma shift_bound (ε : ℝ) (x : E 5) : ‖shift ε x‖ ≤ 3 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by norm_num,le_trans (b := ∑ _i : Fin 5, (1:ℝ)^2)
    (Finset.sum_le_sum fun i _ => ?_) (by norm_num)⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (by rw [shift_apply,Real.norm_eq_abs]; exact drift_le _ _) _

lemma shift_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    {e : X → ℝ} {f : X → E 5}
    (he : ContDiffAt ℝ ∞ e p) (hf : ContDiffAt ℝ ∞ f p)
    (h : Valid (e p) (radii (f p))) :
    ContDiffAt ℝ ∞ (fun y => shift (e y) (f y)) p := by
  rw [contDiffAt_piLp] at hf ⊢
  intro i
  exact drift_smooth (hf i) (scale_smooth he
    (fun j => wall_smooth.contDiffAt.comp p (hf j)) h)

lemma shift_at (h : Valid ε (radii x)) : ContDiffAt ℝ ∞ (shift ε) x :=
  shift_smooth contDiffAt_const contDiffAt_id h

def wallChange (x v : E 5) : Fin 5 → ℝ := fun i => deriv wall (x i) * v i

lemma shift_deriv (h : Valid ε (radii x)) (v : E 5) (i : Fin 5) :
    fderiv ℝ (shift ε) x v i =
      -v i * gate (x i) (scale ε (radii x)) + factor (x i) (scale ε (radii x)) *
        (scale ε (radii x) * wallChange x v i +
          radii x i * slope ε (radii x) (wallChange x v)) := by
  let f := fun t : ℝ => x + t • v
  have h0 : f 0 = x := by simp [f]
  have hd : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hc (j : Fin 5) : HasDerivAt (fun t => f t j) (v j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt _ hd
  have hw (j : Fin 5) : HasDerivAt (fun t => radii (f t) j) (wallChange x v j) 0 := by
    have ht := (wall_smooth.differentiable (by simp) _).hasDerivAt.comp _ (hc j)
    rw [h0] at ht
    exact ht
  have hs := scale_deriv (R := fun t => radii (f t)) hw
    (show Valid ε (radii (f 0)) from h0.symm ▸ h)
  have hm := drift_deriv (hc i) hs
  have ha : DifferentiableAt ℝ (shift ε) (f 0) := h0.symm ▸
    (shift_at h).differentiableAt (by simp)
  have hh := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _
    (ha.hasFDerivAt.comp_hasDerivAt _ hd)
  rw [h0] at hh hm
  exact hh.unique hm

set_option maxHeartbeats 700000 in
theorem shift_kernel (hε : 0 ≤ ε) (h : Valid ε (radii x))
    (ha : 0 ≤ a) (ha' : a < 1) (v : E 5)
    (he : v + a • fderiv ℝ (shift ε) x v = 0) : v = 0 := by
  let r := radii x
  let σ := scale ε r
  let d := wallChange x v
  let u := slope ε r d
  let A := fun i => 1 - a * gate (x i) σ
  let B := fun i => a * (deriv wall (x i) * factor (x i) σ)
  have hp (i : Fin 5) : 0 < A i :=
    sub_pos.mpr ((mul_le_of_le_one_right ha (Real.smoothTransition.le_one _)).trans_lt ha')
  have hB (i : Fin 5) : 0 ≤ B i := mul_nonneg ha (factor_sign _ _)
  have hv (i : Fin 5) :
      A i * v i + a * factor (x i) σ * (σ * d i + r i * u) = 0 := by
    have hi := congrArg (fun y : E 5 => y i) he
    change v i + a * (fderiv ℝ (shift ε) x v i) = 0 at hi
    rw [shift_deriv h] at hi
    dsimp [A,σ,r,u,d]
    linear_combination hi
  have hu : u = 0 := by
    apply slope_zero hε (radii_nonneg x) h hp hB
    intro i
    change A i * (deriv wall (x i) * v i) + B i * (σ * d i + r i * u) = 0
    dsimp [B]
    linear_combination deriv wall (x i) * hv i
  have hd (i : Fin 5) : d i = 0 := by
    have ht : (A i + B i * σ) * d i = 0 := by
      have ht := hv i
      rw [hu] at ht
      dsimp [B,d,wallChange] at ht ⊢
      linear_combination deriv wall (x i) * ht
    exact (mul_eq_zero.mp ht).resolve_left
      (add_pos_of_pos_of_nonneg (hp i) (mul_nonneg (hB i) (scale_pos h).le)).ne'
  ext i
  have ht := hv i
  rw [hd,hu,mul_zero,mul_zero,add_zero,mul_zero,add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (hp i).ne'

end TwoLink.External.Engulf.Grid
