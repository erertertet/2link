module

public import TwoLink.External.MorseHandleSlide

/-!
# The exterior of a single Morse handle

A compact band with just one critical point becomes a smooth product
outside a standard handle. Both coordinate changes agree near the wall
with the hyperbolic shift in the prescribed normal chart.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Normal

open scoped ContDiff Topology Manifold
open Set Filter Manifold Hyperbola

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {x : X} {d : ℝ} (N : Normal n f x)

abbrev outsideBand (d : ℝ) := band f (N.exterior d) (f x-d) (f x+d)

structure ExteriorProduct (N : Normal n f x) (d : ℝ) where
  fits : N.Fits d
  product : ProductOn n f (N.exterior d) (f x-d) (f x+d)
  forward : ∀ y ∈ N.wall d, ∀ t, f y + t ∈ Icc (f x-d) (f x+d) →
    product.go =ᶠ[𝓝 (y,t)] N.move
  reverse : ∀ y ∈ N.wall d, ∀ t, f y - t ∈ Icc (f x-d) (f x+d) →
    product.back =ᶠ[𝓝 (y,t)] fun z => N.move (z.1,-z.2)

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem exterior_product (hf : Smooth n f) (hd : N.Fits d)
    (hk : IsCompact (f ⁻¹' Icc (f x-d) (f x+d)))
    (hr : ∀ y, f y ∈ Icc (f x-d) (f x+d) → Critical n f y → y = x) :
    Nonempty (N.ExteriorProduct d) := by
  have hc := N.exterior_closed d
  have hn (y : X) (hy : y ∈ N.outsideBand d) : ¬ Critical n f y := by
    intro h
    exact N.excludes_center hd.1 ((hr y hy.2 h) ▸ hy.1)
  obtain ⟨P,hP⟩ := relative_band (N.wallModel hf.continuous hd) hf hc (hk.inter_left hc) hn
  exact ⟨⟨hd,P,hP,fun _ hy _ ht => hP.inverse hc hy ht⟩⟩

theorem small_product (hf : Smooth n f) {r : ℝ} (hr : 0 < r)
    (hk : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ y, f y ∈ Icc (f x-r) (f x+r) → Critical n f y → y = x) :
    ∃ d, d < r ∧ Nonempty (N.ExteriorProduct d) := by
  obtain ⟨d,hd,hfit⟩ := N.small_fits hr
  have hsub : Icc (f x-d) (f x+d) ⊆ Icc (f x-r) (f x+r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨d,hd,N.exterior_product hf hfit
    (hk.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hsub))
    fun y hy => hu y (hsub hy)⟩

end TwoLink.External.Morse.Normal
