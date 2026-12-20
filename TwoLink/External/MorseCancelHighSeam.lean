module

public import TwoLink.External.MorseCancelMiddle

/-!
# Agreement of the upper replacement with the product panel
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

lemma foot_scale (p : Sphere 0) {z : A.B.Space} (hz : A.foot D P.e z ∈ D.chart.source) (t : ℝ) :
    axial p (Axis.radial (A.side D P.e z) (-(t-(f D.x-D.d)))) =
      (if 0 < axial p (A.side D P.e z) then 1 else -1) *
        Real.sqrt (f D.x-t+A.weightSq D P.e z) := by
  have hn : A.side D P.e z ≠ 0 := D.bottom_mem hz (A.foot_height D P.e _)
  have hs := D.bottom_sign p hz (A.foot_height D P.e z)
  rw [axial_one_sq] at hs
  rw [sign_radial p hn,side,hs,weightSq,disk]
  ring_nf

lemma mid_finish (C : A.Caps D P.e p δ) (z : A.B.Space)
    (h₁ : W.first.w t = 1) (hm : W.middle.w t = 1) (hp : W.profile t = t) :
    A.middleHeight D P.e p W δ (z,t) = mix (A.light D P.e δ z) t
      (W.highAxis ((if 0 < axial p (A.side D P.e z) then 1 else -1) *
        Real.sqrt (f D.x-t+A.weightSq D P.e z))) := by
  rcases (A.light_bound D P.e δ z).1.eq_or_lt with h|h
  · rw [A.mid_zero _ _ _ _ h.symm,← h,mix_left,hp,ite_self]
  rcases C.split_side h with ⟨hs,hz,_⟩|⟨hs,hz⟩
  · simp only [middleHeight,ite_eq_left hz,ite_eq_left hs,one_mul,Window.bridge,hp,Window.core,hm,
      mix_right,Window.plusAxis]
  simp only [middleHeight,ite_eq_right hz,ite_eq_right hs.not_gt,neg_one_mul,Window.outer,h₁,mul_one,
    Window.minusAxis]

lemma upper_finish (C : A.Caps D P.e p δ) (q : A.B.Space × ℝ)
    (hs : A.foot D P.e q.1 ∈ D.chart.source)
    (h₁ : W.first.w q.2 = 1) (hm : W.middle.w q.2 = 1) (hp : W.profile q.2 = q.2)
    (hc : P.go q ∈ D.chart.source)
    (he : D.chart (P.go q) =
      Axis.negative (D.chart (D.A.incl (P.e q.1)),q.2-(f D.x-D.d)))
    (hf : f (P.go q) = q.2) :
    D.alter (W.upper p δ) (P.go q) = A.middleHeight D P.e p W δ q := by
  rw [alter,ite_eq_left hc,Window.upper,D.chart_height hc,hf,add_sub_cancel,he]
  have h := mid_finish P W C q.1 h₁ hm hp
  rw [← foot_scale P p hs,A.light_eq D P.e δ hs |>.self_of_nhds] at h
  exact h.symm

theorem high_seam [T2Space X] (C : A.Caps D P.e p δ) (hR : D.BottomShift R) (z : A.B.Space) :
    D.alter (W.upper p δ) ∘ P.go =ᶠ[𝓝 (z,f D.x-D.d)] A.middleHeight D P.e p W δ := by
  have ht : f D.x-D.d ∈ Icc (f A.x+A.d) (f D.x-D.d) := right_mem_Icc.mpr W.ab.le
  have hx : ContinuousAt Prod.snd (z,f D.x-D.d) := continuousAt_snd
  have hy : ContinuousAt Prod.fst (z,f D.x-D.d) := continuousAt_fst
  by_cases hb : A.foot D P.e z ∈ D.box
  · have hs := (A.foot_smooth D P.e z).continuousAt.eventually
      (D.chart.open_source.eventually_mem (D.box_source hb))
    have h₁ : f A.x+A.d+W.p ≤ f D.x-D.d := by linarith [W.gap,W.pos]
    filter_upwards [D.finish_chart P hR hb,hy.eventually hs,P.forward z _ ht,
      hx.eventually (W.first.right _ h₁),hx.eventually (W.middle.right _ le_rfl),
      hx.eventually W.profile_far] with q hq hs' hf h₁' hm hp
    exact upper_finish P W C q hs' h₁' hm hp hq.1 hq.2 hf.2.1
  have he := (P.go_smooth z ht).continuousAt.tendsto
  rw [P.finish_eq] at he
  have hf := D.alter_off (W.upper p δ) hb
    (by rw [A.foot_height,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos D.positive])
    (fun _ => W.upper_out p D.positive C.pos C.small)
  filter_upwards [he.eventually hf,P.forward z _ ht,hx.eventually W.profile_far,
    hy.eventually (C.light_off hb)] with q hq hf' hw hh
  rw [comp_apply,hq,hf'.2.1]
  have h := A.mid_zero D P.e p W hh q.2
  rw [hw,ite_self] at h
  exact h.symm

end Stage
end TwoLink.External.Morse
