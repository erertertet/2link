module

public import TwoLink.External.FrameFit

/-!
# One extra trivial summand in a stable frame

The final line is kept separate during surgery so that its behavior
under the radial change of coordinates is explicit.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Product

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Polar

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]

structure Plus (J : ModelWithCorners ℝ A H) (f : M → Y) (k : ℕ) where
  basis : ∀ x, FrameSpace k ≃L[ℝ] Fiber (f x) k
  smooth : ∀ p x, f x ∈ (chart p).source →
    ContMDiffAt J 𝓘(ℝ,FrameSpace k →L[ℝ] Target k) ∞
      (fun z => (coordinates p (f z) k).comp (basis z).toContinuousLinearMap) x

namespace Plus

variable {J : ModelWithCorners ℝ A H} {f : M → Y} {k : ℕ}

def pack (D : Type) [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] (k : ℕ) :
    ((D × E k) × ℝ) ≃L[ℝ] D × E (k+1) :=
  (ContinuousLinearEquiv.prodAssoc ℝ D (E k) ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ D).prodCongr (stack k))

def ofStable (T : Stable J f k) : Plus J f k where
  basis x := (T.basis x).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  smooth p x hx := (T.smooth p x hx).clm_prodMap (contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ))

def stable (T : Plus J f k) : Stable J f (k+1) where
  basis x := ((stack (5+k)).symm.trans (T.basis x)).trans
    (pack (TangentSpace (𝓡 5) (f x)) k)
  smooth p x hx := by
    have h := (T.smooth p x hx).clm_comp
      (contMDiffAt_const (c := (stack (5+k)).symm.toContinuousLinearMap))
    have h' := (contMDiffAt_const (c := (pack (E 5) k).toContinuousLinearMap)).clm_comp h
    apply h'.congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => ContinuousLinearMap.ext fun _ => rfl

end Plus

variable {m n k : ℕ}

def fiberModel (y : Y) (k : ℕ) : Fiber y k ≃L[ℝ] Target k :=
  ((tangentSpaceCastModel (𝓡 5) y).prodCongr (ContinuousLinearEquiv.refl ℝ (E k))).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)

def asEquiv {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
    {a : D →L[ℝ] F} (ha : a.IsInvertible) : D ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofBijective a (LinearMap.ker_eq_bot.mpr ha.bijective.1)
    (LinearMap.range_eq_top.mpr ha.bijective.2)

variable {g : P m n → Y}

lemma fiber_invertible (dim : m + n = 5)
    (hg : IsSmoothEmbedding (I m n) (𝓡 5) ∞ g) (z : P m n) (k : ℕ) :
    ((fiberModel (g z) k).toContinuousLinearMap.comp (basis g k z)).IsInvertible := by
  refine Match.invertible ?_ ((fiberModel (g z) k).injective.comp (basis_injective hg k z))
  simp only [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
  omega

def basisEquiv (dim : m + n = 5)
    (hg : IsSmoothEmbedding (I m n) (𝓡 5) ∞ g) (z : P m n) (k : ℕ) :
    W m n k ≃L[ℝ] Fiber (g z) k :=
  (asEquiv (fiber_invertible dim hg z k)).trans (fiberModel (g z) k).symm

lemma basisEquiv_apply (dim : m + n = 5) (hg : IsSmoothEmbedding (I m n) (𝓡 5) ∞ g)
    (z : P m n) (w : W m n k) : basisEquiv dim hg z k w = basis g k z w :=
  (fiberModel (g z) k).symm_apply_apply _

end TwoLink.External.FrameTube.Product
