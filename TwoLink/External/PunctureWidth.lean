module

public import TwoLink.External.PunctureAngular
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth coordinates adapted to the latitudes

The slope variable is the fourth coordinate divided by the norm of
the first three coordinates. A smooth strictly positive replacement for
the norm, equal to the norm near all cutting latitudes, makes these
coordinates regular on the entire ball.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric Polar

variable {m : ℕ}

structure Width (m : ℕ) where
  ψ : E 3 → ℝ
  smooth : ContDiff ℝ ∞ ψ
  pos : ∀ z, 0 < ψ z
  norm : ∀ i : Fin m, ∀ z, scale i / 3 ≤ ‖z‖ → ψ z = ‖z‖
  Q : ℝ
  bound : ∀ z ∈ sourceBall, ∀ s : ℝ, |s| ≤ 1 → |s / ψ z| ≤ Q

theorem exists_width (m : ℕ) : Nonempty (Width m) := by
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : Fin m, a < scale i / 3 := by
    rw [eventually_all]
    intro i
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (scale_pos i) (by norm_num)))
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hb⟩ := (hp.and hh).exists
  let b : ContDiffBump (0 : E 3) := ⟨a/2,a,by positivity,by linarith⟩
  let ψ (z : E 3) := Real.sqrt (‖z‖ ^ 2 + b z)
  have hpos (z : E 3) : 0 < ‖z‖ ^ 2 + b z := by
    by_cases h : z = 0
    · subst z
      rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
      positivity
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) b.nonneg
  have hs : ContDiff ℝ ∞ ψ :=
    ((contDiff_norm_sq ℝ).add b.contDiff).sqrt (fun z => (hpos z).ne')
  have hψ (z) : 0 < ψ z := Real.sqrt_pos.mpr (hpos z)
  obtain ⟨x,_,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,zero_mem⟩
    hs.continuous.continuousOn
  refine ⟨⟨ψ,hs,hψ,?_,1 / ψ x,?_⟩⟩
  · intro i z hz
    have he : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact (hb i).le.trans hz)
    unfold ψ
    rw [he,add_zero,Real.sqrt_sq (norm_nonneg _)]
  · intro z hz s hs
    rw [abs_div,abs_of_pos (hψ z)]
    exact div_le_div₀ zero_le_one hs (hψ x) (hm hz)

namespace Width

variable (W : Width m)

def coord (ε : ℝ) (x : Base) : Base := (ε • x.1,x.2 / W.ψ x.1)

def undo (ε : ℝ) (u : Base) : Base := (ε⁻¹ • u.1,u.2 * W.ψ (ε⁻¹ • u.1))

lemma left {ε : ℝ} (he : 0 < ε) (x : Base) : W.undo ε (W.coord ε x) = x := by
  unfold undo coord
  simp only [inv_smul_smul₀ he.ne',div_mul_cancel₀ _ (W.pos _).ne',Prod.mk.eta]

lemma coord_smooth (ε : ℝ) : ContDiff ℝ ∞ (W.coord ε) := by
  have h : ContDiff ℝ ∞ (fun x : Base => ε • x.1) := by fun_prop
  exact h.prodMk
    (contDiff_snd.div (W.smooth.comp contDiff_fst) (fun x => (W.pos x.1).ne'))

lemma undo_smooth (ε : ℝ) : ContDiff ℝ ∞ (W.undo ε) := by
  have h : ContDiff ℝ ∞ (fun x : Base => ε⁻¹ • x.1) := by fun_prop
  exact h.prodMk (contDiff_snd.mul (W.smooth.comp h))

lemma coord_bound {ε : ℝ} (he : 0 < ε) {x : Body} (hx : ‖frame x‖ ≤ 1) :
    ‖(W.coord ε x.1).1‖ ≤ ε := by
  change ‖ε • x.1.1‖ ≤ ε
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact mul_le_of_le_one_right he.le (frame_bound hx).1

lemma coord_region {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {x : Body} (hx : ‖frame x‖ ≤ 1) :
    W.coord ε x.1 ∈ Projection.region W.Q := by
  refine ⟨?_,?_⟩
  · exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (W.coord_bound he hx).trans he')
  · have hz : x.1.1 ∈ sourceBall := mem_closedBall.mpr (by rw [dist_zero_right]; exact (frame_bound hx).1)
    exact abs_le.mp (W.bound _ hz _ (frame_bound hx).2.1)

lemma coord_latitude (ε : ℝ) (i : Fin m) (x : Sphere 2) {r : ℝ} (hr : 1/3 ≤ r) :
    W.coord ε (r • latitude i x).1 = ((ε * scale i) • (r • x.val),slope i) := by
  have hp : 0 < r := by linarith
  have hn : ‖r • (scale i • x.val)‖ = r * scale i := by
    simp [norm_smul,abs_of_pos hp,abs_of_pos (scale_pos i)]
  have hψ : W.ψ (r • (scale i • x.val)) = r * scale i :=
    (W.norm i _ (by rw [hn]; nlinarith [scale_pos i])).trans hn
  change (ε • (r • (scale i • x.val)), (r * (slope i * scale i)) / W.ψ (r • (scale i • x.val))) = _
  rw [hψ]
  congr 1
  · rw [smul_smul,smul_smul,smul_smul,show ε * r * scale i = ε * scale i * r by ring]
  · exact (div_eq_iff (mul_pos hp (scale_pos i)).ne').mpr (by ring)


/-- In the half-ball the slice with a prescribed slope never reaches
farther out on its disk than the intended cutting latitude. -/
lemma cut_bound (i : Fin m) {ε : ℝ} (he : 0 < ε) {x : Body}
    (hx : ‖frame x‖ ≤ (midpoint : ℝ)) (hq : (W.coord ε x.1).2 = slope i) :
    ‖(W.coord ε x.1).1‖ ≤ ε * scale i * (midpoint : ℝ) := by
  change ‖ε • x.1.1‖ ≤ ε * scale i * ((1:ℝ)/2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  by_contra! h
  have hψ := W.norm i x.1.1 (by linarith [scale_pos i])
  change x.1.2 / W.ψ x.1.1 = slope i at hq
  have hs := (div_eq_iff (W.pos _).ne').mp hq
  rw [hψ] at hs
  have hb := frame_sq x
  rw [hs,mul_pow] at hb
  have hn : ‖frame x‖ ≤ 1/2 := hx
  have hm : (1 + slope i ^ 2) * ‖x.1.1‖ ^ 2 ≤ (1/2 : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (frame x),sq_nonneg x.2]
  have hh : (scale i * (1/2)) ^ 2 < ‖x.1.1‖ ^ 2 := by nlinarith [scale_pos i]
  have hk := mul_lt_mul_of_pos_left hh (show 0 < 1 + slope i ^ 2 by positivity)
  rw [mul_pow,← mul_assoc,scale_sq,one_mul] at hk
  exact hm.not_gt hk

end Width

end TwoLink.External.Puncture
