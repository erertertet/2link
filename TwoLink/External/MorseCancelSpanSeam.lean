module

public import TwoLink.External.MorseCancelSaddleBound
public import TwoLink.External.MorseCancelSpanPanel
public import TwoLink.External.MorseCancelCollar

/-!
# The two physical stripes at the ends of the regular product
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

def exitStripe (A : Stage f 1 2) {b : ℝ} {B : Level 2 f b}
    {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f b}
    (P : Passage A.B B L R) : Stripe B.Space :=
  ⟨A.beltCurve.push P.e,A.beltCurve_smooth.push _,A.d,A.positive⟩

def entryStripe (D : Stage f 2 1) : Stripe D.A.Space :=
  ⟨D.attachCurve,D.attachCurve_smooth,D.d,D.positive⟩

def pairHeight (δ : ℝ) (q : A.B.Space × ℝ) :=
  S.band S' δ ((A.exitStripe P).square δ (P.e q.1)) (D.entryStripe.square δ (P.e q.1)) q.2

theorem pair_panel [T2Space X] (C : (A.exitStripe P).Joint D.entryStripe g δ) :
    ∃ M : ProductPanel A.B (f D.x-D.d) (f A.x-A.d) (f D.x+D.d),
      M.g = pairHeight P S S' δ :=
  C.band_panel A D P.e rfl rfl S S'

end TwoLink.External.Morse.Stage
