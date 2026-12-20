module

public import TwoLink.External.PeakMatch
public import TwoLink.External.LevelSurface
public import TwoLink.External.MorsePeakExistence

/-!
# Consecutive handles with a marked intermediate level

The intersection number counts actual points. Both complements remain
connected whenever a change of the intermediate surface transports the
curves by a diffeomorphism.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} (H : B.Height)

structure Peak where
  A : Stage H.f 1 2
  D : Stage H.f 2 1
  pair : A.Consecutive D
  c : ℝ
  lo : H.f A.x + 2*A.d < c
  hi : c < H.f D.x - 2*D.d
  Y : Level 2 H.f c
  T : Curve.Tube Y.Space
  U : Curve.Tube Y.Space
  meeting : Meeting A D Y T U
  finite : (T.trace ∩ U.trace).Finite
  freeT : IsPreconnected T.traceᶜ
  freeU : IsPreconnected U.traceᶜ

namespace Peak

variable {H} (p : H.Peak)

def count : ℕ := (p.T.trace ∩ p.U.trace).ncard

lemma inside : p.c ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · linarith [p.lo,p.A.positive,p.pair.low]
  linarith [p.hi,p.D.positive,p.pair.high]

end Peak
end TwoLink.External.FibreBody.Height
