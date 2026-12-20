module

public import TwoLink.External.FibreBody

/-!
# Ball parametrizations with a free boundary diffeomorphism

A regular flow from the first Morse chart to the rim identifies the
two spheres by a diffeomorphism. We keep track of that map explicitly.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open Set Function Filter Metric Manifold Topology
open scoped Topology Manifold ContDiff

structure LooseBall (B : FibreBody) where
  f : E 3 → B.X
  smooth : ∀ x ∈ closedBall (0:E 3) 1, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x
  immersion : ∀ x ∈ closedBall (0:E 3) 1, Injective (mfderiv (𝓡 3) (𝓡 3) f x)
  inj : InjOn f (closedBall 0 1)
  image : f '' closedBall 0 1 = B.K
  interior : MapsTo f (ball 0 1) (interior B.K)
  h : Sphere 2 ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere 2
  rim : ∀ᶠ r in 𝓝 (1:ℝ), r ≤ 1 → ∀ x : Sphere 2, f (r • x.val) = B.c (h x,1-r)

variable {B : FibreBody}

lemma LooseBall.into (T : B.LooseBall) : MapsTo T.f (closedBall 0 1) B.K :=
  mapsTo_iff_image_subset.mpr T.image.le

def Ball.loose (T : B.Ball) : B.LooseBall :=
  ⟨T.f,T.smooth,T.immersion,T.inj,T.image,T.interior,Diffeomorph.refl _ _ ∞,T.rim⟩

end TwoLink.External.FibreBody
