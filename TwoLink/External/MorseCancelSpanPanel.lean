module

public import TwoLink.External.MorseCancelSpanPartial
public import TwoLink.External.MorseCancelSpanMotion

/-!
# Product panel for a cancelling pair of index one and two

Outside the overlap or on the common axis a vertical motion works.
At every other point of the overlap one of the two squared radii
varies to first order in a horizontal direction.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Stripe.Joint

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ}
  (A : Stage f 1 2) (D : Stage f 2 1) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  {T U : Stripe D.A.Space} {g : SquarePlane → D.A.Space} {δ : ℝ}
  (C : T.Joint U g δ) (hT : T.d = A.d) (hU : U.d = D.d)
  (S : Span (f A.x) A.d (f D.x) D.d) (S' : Span (1-f D.x) D.d (1-f A.x) A.d)

include C hT hU

set_option maxHeartbeats 500000 in
lemma band_slope (z : A.B.Space) {t : ℝ} (ht : t ∈ Icc (f A.x+A.d) (f D.x-D.d)) :
    MotionSlope A.B
      (fun q => S.band S' δ (T.square δ (e q.1)) (U.square δ (e q.1)) q.2) (z,t) := by
  have hd := C.radius.size.trans_eq hT
  have he := C.partner.size.trans_eq hU
  have hδ := C.radius.positive
  have hx := C.radius.square_bound (e z)
  have hv := C.partner.square_bound (e z)
  by_cases h : (T.square δ (e z) = 0 ∧ U.square δ (e z) = 0) ∨
      fade δ (T.square δ (e z)) = 0 ∨ fade δ (U.square δ (e z)) = 0
  · apply vertical A.B
    have hh := S.band_time S' (x := T.square δ (e z)) (v := U.square δ (e z))
      (t := t) hδ hd he C.radius.small hx hv ht h
    exact hh
  have ha := (fade_bound δ (T.square δ (e z))).1.lt_of_ne
    (fun hh => h (.inr (.inl hh.symm)))
  have hb := (fade_bound δ (U.square δ (e z))).1.lt_of_ne
    (fun hh => h (.inr (.inr hh.symm)))
  by_cases hn : T.square δ (e z) = 0
  · exact C.grow_second A.B e (S.band S' δ) (z := z) (t := t) (fade_active hδ ha) (fade_active hδ hb)
      (fun hh => h (.inl ⟨hn,hh⟩)) (S.band_v S' hδ hd he C.radius.small hx hv ht ha hb)
  exact C.grow_first A.B e (S.band S' δ) (z := z) (t := t) (fade_active hδ ha) (fade_active hδ hb)
    hn (S.band_x S' hδ hd he C.radius.small hx hv ht ha hb)

theorem band_panel [T2Space X] :
    ∃ M : ProductPanel A.B (f D.x-D.d) (f A.x-A.d) (f D.x+D.d),
      M.g = fun q => S.band S' δ (T.square δ (e q.1)) (U.square δ (e q.1)) q.2 := by
  have hd := C.radius.size.trans_eq hT
  have he := C.partner.size.trans_eq hU
  refine ⟨⟨_,?_,fun _ ht => C.band_slope A D e hT hU S S' _ ht,?_⟩,rfl⟩
  · intro q ht
    have hy : ContMDiffAt (timeModel 2) (𝓡 2) ∞ (fun z : A.B.Space × ℝ => e z.1) q :=
      (e.contMDiff _).comp q contMDiffAt_fst
    exact S.band_smooth S' ((C.radius.square_smooth _).comp q hy)
      ((C.partner.square_smooth _).comp q hy) contMDiffAt_snd ht
      (C.radius.square_bound _).1 (C.partner.square_bound _).1
  intro q ht
  exact S.band_range S' C.radius.positive hd he C.radius.small
    (C.radius.square_bound _) (C.partner.square_bound _) ht

end TwoLink.External.Morse.Cancellation.Stripe.Joint
