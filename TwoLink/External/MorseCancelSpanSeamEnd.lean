module

public import TwoLink.External.MorseCancelSpanSeamFace
public import TwoLink.External.MorseCancelSpanSeamModel

/-!
# The reflected saddle agrees with the product on a neighborhood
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
theorem pair_end (hR : D.BottomShift R) (C : D.entryStripe.Joint (A.exitStripe P) g δ)
    (J : Ramp 0 D.d) (z : A.B.Space) :
    D.alter (fun w => 1-Saddle.model
      ⟨S',C.bearing,J,C.radius.positive,C.radius.size,C.radius.small⟩ w.swap) ∘ P.go
      =ᶠ[𝓝 (z,f D.x-D.d)] pairHeight P S S' δ := by
  let F : Saddle (1-f D.x) D.d (1-f A.x) A.d δ :=
    ⟨S',C.bearing,J,C.radius.positive,C.radius.size,C.radius.small⟩
  change D.alter (fun w => 1-F.model w.swap) ∘ P.go =ᶠ[𝓝 (z,f D.x-D.d)] pairHeight P S S' δ
  have hx : ContinuousAt Prod.snd (z,f D.x-D.d) := continuousAt_snd
  have hy : ContinuousAt Prod.fst (z,f D.x-D.d) := continuousAt_fst
  have hm := hx.eventually (S.band_right S' δ)
  by_cases hb : D.A.incl (P.e z) ∈ D.box
  · have hs := (D.A.continuous.comp P.e.continuous).continuousAt.eventually
      (D.chart.open_source.eventually_mem (D.box_source hb))
    have hu : Tendsto (fun t : ℝ => 1-t) (𝓝 (f D.x-D.d)) (𝓝 (1-f D.x+D.d)) := by
      rw [show 1-f D.x+D.d = 1-(f D.x-D.d) by ring]
      exact (continuousAt_const.sub continuousAt_id).tendsto
    filter_upwards [D.finish_chart P hR hb,hy.eventually hs,
      hx.eventually (hu.eventually F.face_times),hm] with q hq hs' ht hw
    rw [comp_apply,alter,ite_eq_left hq.1,hq.2,pairHeight,hw]
    have hr := entry_limit (D := D) (z := P.e q.1) hs'
    have hh := F.face_model (v := (A.exitStripe P).square δ (P.e q.1)) ht
      (entry_size (D := D) (z := P.e q.1) hs') C.radius hr entry_draw
      (fun h => congrArg ((A.exitStripe P).square δ) (entry_draw h))
    rw [show 1-q.2-(1-f D.x+D.d) = -(q.2-(f D.x-D.d)) by ring,
      show 1-q.2-(1-f D.x) = f D.x-q.2 by ring] at hh
    exact congrArg (1-·) hh
  have ht := right_mem_Icc.mpr S.ab.le
  have he := (P.go_smooth z ht).continuousAt.tendsto
  rw [P.finish_eq] at he
  have hf := D.alter_off (fun w => 1-F.model w.swap) hb
    (by rw [D.A.height,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos D.positive])
    (fun _ ht' hw => by rw [F.swap_off ht' hw,sub_sub_cancel])
  have hn : P.e z ∉ D.entryStripe.patch := fun h => hb (entry_box h)
  have hp : 2*δ < D.entryStripe.square δ (P.e z) := by
    rw [Stripe.square,ite_eq_right hn]
    linarith [C.radius.positive]
  have hs := P.e.continuous.continuousAt.eventually
    ((C.radius.square_smooth (P.e z)).continuousAt.eventually (lt_mem_nhds hp))
  filter_upwards [he.eventually hf,P.forward z _ ht,hm,hy.eventually hs] with q hq hq' hw hs'
  rw [comp_apply,hq,hq'.2.1,pairHeight,hw,fade_big C.radius.positive (le_of_lt hs'),mix_left,
    sub_sub_cancel]

end TwoLink.External.Morse.Stage
