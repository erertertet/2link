module

public import TwoLink.External.MorseCancelMiddle
public import TwoLink.External.MorseCancelLowEnd

/-!
# Agreement of the lower replacement with the product panel
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable {A : Stage f 0 3} {D : Stage f 1 2} {p : Sphere 0} {δ t : ℝ}
  {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
  (P : Passage A.B D.A L R) (W : Window (f A.x-A.d) (f A.x+A.d) (f D.x-D.d) (f D.x+D.d))
variable (J : Ramp (f A.x) (f A.x+A.d))

omit [IsManifold (𝓡 3) ∞ X] in
lemma top_angle {z : A.B.Space} (hz : z ∈ A.home) :
    (A.chart (A.B.incl z)).2 = Real.sqrt A.d • (A.angle z).val := by
  have hh := A.crossing.upper.sphere_norm (A.home_iff.mp hz)
  rw [A.upper_read,Prod.fst_swap] at hh
  rw [angle,Face.sphereInv,A.upper_read,Prod.fst_swap,← hh,unit_val (show (A.chart (A.B.incl z)).2 ≠ 0 from
    norm_pos_iff.mp (hh.symm ▸ Real.sqrt_pos_of_pos A.positive)),smul_inv_smul₀]
  exact (hh.trans_ne (Real.sqrt_pos_of_pos A.positive).ne')

omit [IsManifold (𝓡 3) ∞ X] in
lemma top_angle_scale {z : A.B.Space} (hz : z ∈ A.home) (t : ℝ) :
    Axis.radial (A.chart (A.B.incl z)).2 (t-(f A.x+A.d)) =
      Real.sqrt (t-f A.x) • (A.angle z).val := by
  rw [Axis.radial_scale (norm_eq_of_mem_sphere (A.angle z)) (Real.sqrt_pos_of_pos A.positive)
    (top_angle hz),Real.sq_sqrt A.positive.le]
  ring_nf

lemma under_start (p : Sphere 0) (δ : ℝ) {z : A.B.Space} (hz : z ∈ A.home)
    (hp : f A.x < t) (hJ : J.w t = 1) (hm : W.middle.w t = 0) :
    W.under J (A.anchor D P.e p) (A.glow D P.e δ)
      (Axis.radial (A.chart (A.B.incl z)).2 (t-(f A.x+A.d))) =
    W.bridge (A.light D P.e δ z) (A.cosine D P.e p z) (A.weightSq D P.e z) t := by
  rw [top_angle_scale hz,W.under_polar _ _ _ _ (Real.sqrt_pos_of_pos (sub_pos.mpr hp)),
    Window.baseWeight,Real.sq_sqrt (sub_pos.mpr hp).le,add_sub_cancel,hJ,mix_right,
    A.glow_angle D P.e δ hz,Window.bridge,Window.core,hm,mix_left]
  rfl

theorem low_seam [T2Space X] (p : Sphere 0) (δ : ℝ) (hL : A.TopShift L) (z : A.B.Space) :
    A.alter (W.under J (A.anchor D P.e p) (A.glow D P.e δ) ∘ Prod.snd) ∘ P.go
      =ᶠ[𝓝 (z,f A.x+A.d)] A.middleHeight D P.e p W δ := by
  have hx : ContinuousAt Prod.snd (z,f A.x+A.d) := continuousAt_snd
  by_cases hz : z ∈ A.home
  · have hy : ContinuousAt Prod.fst (z,f A.x+A.d) := continuousAt_fst
    have hp : f A.x < f A.x+A.d := lt_add_of_pos_right _ A.positive
    filter_upwards [A.start_chart P hL (A.minimum_home.mp hz),hy.eventually (A.home_open.eventually_mem hz),
      hx.eventually (lt_mem_nhds hp),hx.eventually (J.right _ le_rfl),
      hx.eventually (W.middle.left _ le_rfl),A.middle_inside D P.e p W hz δ _]
      with q hq hq' hp' hJ hW hm
    rw [hm,comp_apply,alter,ite_eq_left hq.1,comp_apply,hq.2]
    exact under_start P W J p δ hq' hp' hJ hW
  have ht : f A.x+A.d ∈ Icc (f A.x+A.d) (f D.x-D.d) := left_mem_Icc.mpr W.ab.le
  have he := (P.go_smooth z ht).continuousAt.tendsto
  rw [P.start_eq] at he
  have hf := A.alter_off (W.under J (A.anchor D P.e p) (A.glow D P.e δ) ∘ Prod.snd)
    (mt A.minimum_home.mpr hz) (by rw [A.B.height,add_sub_cancel_left,abs_of_pos A.positive])
    (fun y _ hw => by rw [minimum_width] at hw; exact ((sq_nonneg _).not_gt hw).elim)
  filter_upwards [he.eventually hf,P.forward z _ ht,hx.eventually (W.first.left _ le_rfl),
    A.middle_outside D P.e p W hz δ _] with q hq hf' hw hm
  rw [hm,Window.outer,hw,mul_zero,mix_left,comp_apply,hq,hf'.2.1]

end Stage
end TwoLink.External.Morse
