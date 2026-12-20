module

public import TwoLink.External.MorseCancelSpanSeamFace
public import TwoLink.External.MorseCancelSpanSeamModel

/-!
# The lower saddle agrees with the product on a neighborhood
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Stage

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold Hyperbola SurgerySpace Cancellation

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ}
  {A : Stage f 1 2} {D : Stage f 2 1}
  {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
  (P : Passage A.B D.A L R)
  (S : Span (f A.x) A.d (f D.x) D.d) (S' : Span (1-f D.x) D.d (1-f A.x) A.d)
  {δ : ℝ} {g : SquarePlane → D.A.Space}

variable [T2Space X]

set_option maxHeartbeats 500000 in
theorem pair_start (hL : A.TopShift L) (C : (A.exitStripe P).Joint D.entryStripe g δ)
    (J : Ramp 0 A.d) (z : A.B.Space) :
    A.alter (Saddle.model ⟨S,C.bearing,J,C.radius.positive,C.radius.size,C.radius.small⟩) ∘ P.go
      =ᶠ[𝓝 (z,f A.x+A.d)] pairHeight P S S' δ := by
  let F : Saddle (f A.x) A.d (f D.x) D.d δ :=
    ⟨S,C.bearing,J,C.radius.positive,C.radius.size,C.radius.small⟩
  change A.alter F.model ∘ P.go =ᶠ[𝓝 (z,f A.x+A.d)] pairHeight P S S' δ
  have hx : ContinuousAt Prod.snd (z,f A.x+A.d) := continuousAt_snd
  have hy : ContinuousAt Prod.fst (z,f A.x+A.d) := continuousAt_fst
  have hm := hx.eventually (S.band_left S' δ)
  by_cases hb : A.B.incl z ∈ A.box
  · have hs := A.B.continuous.continuousAt.eventually
      (A.chart.open_source.eventually_mem (A.box_source hb))
    filter_upwards [A.start_chart P hL hb,hy.eventually hs,hx.eventually F.face_times,hm]
      with q hq hs' ht hw
    rw [comp_apply,alter,ite_eq_left hq.1,hq.2,pairHeight,hw]
    have hr := exit_limit P (z := q.1) hs'
    exact F.face_model ht (exit_size (z := q.1) hs') C.radius hr (exit_draw P)
      (fun h => congrArg (D.entryStripe.square δ) (exit_draw P h))
  have ht := left_mem_Icc.mpr S.ab.le
  have he := (P.go_smooth z ht).continuousAt.tendsto
  rw [P.start_eq] at he
  have hf := A.alter_off F.model hb
    (by rw [A.B.height,add_sub_cancel_left,abs_of_pos A.positive]) (fun _ => F.off_box)
  have hn : P.e z ∉ (A.exitStripe P).patch := fun h => hb (exit_box P h)
  have hp : 2*δ < (A.exitStripe P).square δ (P.e z) := by
    rw [Stripe.square,ite_eq_right hn]
    linarith [C.radius.positive]
  have hs := P.e.continuous.continuousAt.eventually
    ((C.radius.square_smooth (P.e z)).continuousAt.eventually (lt_mem_nhds hp))
  filter_upwards [he.eventually hf,P.forward z _ ht,hm,hy.eventually hs] with q hq hq' hw hs'
  rw [comp_apply,hq,hq'.2.1,pairHeight,hw,fade_big C.radius.positive (le_of_lt hs'),mix_left]

end TwoLink.External.Morse.Stage
