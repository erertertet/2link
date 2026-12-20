module

public import TwoLink.External.MorseCancelSaddle

/-!
# Range estimates and polar formulas for the saddle panel
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold

namespace Saddle

variable {α d β e δ : ℝ} (F : Saddle α d β e δ) {x : E 1} {y : E 2}
  {q : Sphere 1} {r t : ℝ} {z : Seat}

def polar (x : E 1) (r c v : ℝ) :=
  let t := α+(r^2-‖x‖^2)
  mix (fade δ (‖x‖^2)) t
    (mix (F.J.w (r^2)) (F.S.tip (r*c)) (F.edge t r v))

lemma model_polar (x : E 1) (q : Sphere 1) (hr : 0 < r) :
    F.model (x,r • q.val) =
      F.polar x r (latitude (F.B.center x) q) (F.B.sq x q) := by
  simp only [model,stopX,innerPart,old,height,axis,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,norm_eq_of_mem_sphere q,mul_one,axial_smul,unit_smul q hr,polar,latitude]

include F in
lemma arg_bound (hr : r^2 ≤ 3*d) (s : ℝ) (hs : s ∈ Icc (-1) 1) :
    (r*s)^2 ≤ 4*((β+e)-(α-d)) := by
  have hh : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  rw [mul_pow]
  linarith [F.S.ab,F.S.bv,F.S.d_pos,mul_le_mul_of_nonneg_left hh (sq_nonneg r)]

lemma edge_order (hr : r^2 ≤ 3*d) (ht : t ∈ Icc (α-d) (α+d)) {v : ℝ}
    (hv : v ∈ Icc 0 (4*δ)) : F.S.tip (r*(1-v)) ≤ F.S.hill t := by
  have hh := F.S.tip_range (F.arg_bound hr (1-v) (by
    constructor <;> linarith [F.small,hv.1,hv.2]))
  exact hh.2.trans (F.S.hill_range ⟨ht.1,ht.2.trans F.S.ab.le⟩).1

lemma tip_above (hr : r^2 ≤ 3*d) (ht : t ∈ Icc (α-d) (α+d)) :
    t ≤ F.S.tip r := by
  have hh := F.S.tip_range (z := r) (by linarith [F.S.ab,F.S.bv,F.S.d_pos])
  linarith [ht.2,hh.1,F.S.pos]

lemma tip_inside (hr : r^2 ≤ 3*d) : F.S.tip r ∈ Icc (α-d) (β+e) := by
  obtain ⟨h,h'⟩ := F.S.tip_range (z := r) (by linarith [F.S.ab,F.S.bv,F.S.d_pos])
  constructor <;> linarith [F.S.ua,F.S.gap,F.S.pos,F.S.bv]

lemma tip_small (hs : r^2 ≤ 4*((β+e)-(α-d))) : F.S.tip r ∈ Icc (α-d) (β+e) := by
  obtain ⟨h,h'⟩ := F.S.tip_range hs
  constructor <;> linarith [F.S.ua,F.S.gap,F.S.pos,F.S.bv]

lemma model_range (hz : z ∈ block 1 2 d) (hh : |height z| ≤ d) :
    F.model z ∈ Icc (α-d) (β+e) := by
  have hr : ‖z.2‖^2 ≤ 3*d :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le _)).trans (block_bound hz)
  have ht : old α z ∈ Icc (α-d) (β-e) := by
    rw [old]
    rw [abs_le] at hh
    constructor <;> linarith [F.S.ab,hh.1,hh.2]
  have h := F.S.hill_range ht
  apply mix_range (fade_bound _ _) ⟨ht.1,ht.2.trans F.S.bv.le⟩
  apply mix_range (F.J.bound _) (F.tip_inside ((axial_sq _ _).trans hr))
  apply mix_range (fade_bound _ _) ⟨by linarith [h.1,F.S.ua,F.S.pos],h.2.trans F.S.bv.le⟩
  have hv := F.B.bound z.1 (unit z.2)
  exact F.tip_small (F.arg_bound hr _ (by constructor <;> linarith [hv.1,hv.2,F.small]))

end Saddle
end TwoLink.External.Morse.Cancellation
