module

public import TwoLink.External.TwistedIndex
public import TwoLink.External.LevelMove
public import TwoLink.External.CurveTwist

/-!
# Passage through a twisted horizontal surgery

Motion gives product coordinates through the regular band. Its top
parameterization is the inverse of the diffeomorphism transporting a
point from the top down to the bottom.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c}

structure Motion (T : H.Horizontal Y P) (D : Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ Y.Space) where
  go : Y.Space × ℝ → T.site.twisted.result.X
  localD : ∀ q, |q.2| < 3 → IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ go q
  value : ∀ q, |q.2| < 3 → T.twistedHeight.f (go q) = c + T.W.δ*q.2
  inj : InjOn go (univ ×ˢ Ioo (-3:ℝ) 3)
  full : ∀ w, |T.twistedHeight.f w-c| ≤ 2*T.W.δ → ∃ q, |q.2| < 3 ∧ go q = w
  start : ∀ q, -3 < q.2 → q.2 < -1 → go q = T.site.twisted.t.transfer (T.W.move q)
  finish : ∀ q, 1 < q.2 → q.2 < 3 →
    go q = T.site.twisted.t.transfer (T.W.move (D.symm q.1,q.2))

end TwoLink.External.FibreBody.Height.Horizontal
