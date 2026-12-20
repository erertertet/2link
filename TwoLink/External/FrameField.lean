module

public import TwoLink.External.GPOutside

/-!
# Stable tangent frames and transverse fields

The frame data are along a map into a five-manifold. Smoothness is
expressed in the target atlas and pulls back to any smooth parameter
manifold. Transversality at a sphere is a direct-sum condition, with
no metric on the target required.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]

abbrev S := Sphere 2

abbrev chart (p : Y) := chartAt (E 5) p

def coord (p y : Y) : TangentSpace (𝓡 5) y →L[ℝ] E 5 :=
  mvfderiv (𝓡 5) (chart p) y

def stabilizedCoord (k : ℕ) (p y : Y) :
    (TangentSpace (𝓡 5) y × E k) →L[ℝ] (E 5 × E k) :=
  (coord p y).prodMap (ContinuousLinearMap.id ℝ _)

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth trivialization of the pulled-back tangent bundle after
adding a trivial summand of rank k. -/
structure Stable (I : ModelWithCorners ℝ A H) (f : M → Y) (k : ℕ) where
  basis : ∀ x, E (5+k) ≃L[ℝ] (TangentSpace (𝓡 5) (f x) × E k)
  smooth : ∀ p x, f x ∈ (chart p).source →
    ContMDiffAt I 𝓘(ℝ,E (5+k) →L[ℝ] (E 5 × E k)) ∞
      (fun z => (stabilizedCoord k p (f z)).comp (basis z).toContinuousLinearMap) x

namespace Stable

variable {I : ModelWithCorners ℝ A H} {f : M → Y} {k : ℕ} (T : Stable I f k)

def comp {B G N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ B G} {g : N → M} (hg : ContMDiff J I ∞ g) :
    Stable J (f ∘ g) k where
  basis x := T.basis (g x)
  smooth p x hx := (T.smooth p _ hx).comp x (hg x)

end Stable

/-- A frame of complementary rank modulo the tangent space, varying
smoothly along the embedded sphere. -/
structure Transverse {m : ℕ} (f : Sphere m → Y) where
  field : ∀ x, E (5-m) →L[ℝ] TangentSpace (𝓡 5) (f x)
  smooth : ∀ p x, f x ∈ (chart p).source →
    ContMDiffAt (𝓡 m) 𝓘(ℝ,E (5-m) →L[ℝ] E 5) ∞
      (fun z => (coord p (f z)).comp (field z)) x
  independent : ∀ x (v : TangentSpace (𝓡 m) x) (u : E (5-m)),
    mfderiv (𝓡 m) (𝓡 5) f x v + field x u = 0 → v = 0 ∧ u = 0

variable [IsManifold (𝓡 5) ∞ Y]

lemma coord_bijective {p y : Y} (hy : y ∈ (chart p).source) : Bijective (coord p y) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).bijective.comp
    ((mdifferentiable_chart (I := 𝓡 5) p).mfderiv_bijective hy)

lemma stable_bijective (k : ℕ) {p y : Y} (hy : y ∈ (chart p).source) :
    Bijective (stabilizedCoord k p y) :=
  (coord_bijective hy).prodMap bijective_id

end TwoLink.External.FrameTube
