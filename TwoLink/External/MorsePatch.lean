module

public import TwoLink.External.MorseFamily
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localized linear perturbations of a real-valued function
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    {U K : Set X} {x : X}

structure Patch (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X] (U : Set X) where
  p : X
  coord : X → E n
  smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ coord
  zero : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, coord y = 0

namespace Patch

variable (A : Patch n U)

def core : Set X :=
  (chart n A.p).source ∩ interior {y | A.coord y = chart n A.p y}

lemma open_core : IsOpen A.core := (chart n A.p).open_source.inter isOpen_interior

def localCore : Set (E n) := chart n A.p '' A.core

lemma local_formula {z : E n} (hz : z ∈ A.localCore) :
    ∀ᶠ y in 𝓝 z, A.coord ((chart n A.p).symm y) = y := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hs := (chart n A.p).map_source hx.1
  have hm : (chart n A.p).symm (chart n A.p x) ∈ A.core := ((chart n A.p).left_inv hx.1).symm ▸ hx
  filter_upwards [((chart n A.p).symm.continuousAt hs).preimage_mem_nhds
    (A.open_core.mem_nhds hm),(chart n A.p).open_target.mem_nhds hs] with y hy ht
  exact (show A.coord ((chart n A.p).symm y) = chart n A.p ((chart n A.p).symm y)
    from interior_subset hy.2).trans ((chart n A.p).right_inv ht)

lemma target : A.localCore ⊆ (chart n A.p).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (chart n A.p).map_source hx.1

end Patch

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

lemma cutoff (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]
    {U : Set X} {x : X} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ b : X → ℝ, Smooth n b ∧ (∀ᶠ y in 𝓝 x, b y = 1) ∧
      ∀ z ∉ U, ∀ᶠ y in 𝓝 z, b y = 0 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (E n) X
  obtain ⟨b,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := ⊤) hu.isClosed_compl isClosed_singleton
    (disjoint_singleton_right.mpr (notMem_compl_iff.mpr hx))
  exact ⟨b,b.contMDiff,h₁.filter_mono (nhds_le_nhdsSet (mem_singleton x)),
    fun _ hz => h₀.filter_mono (nhds_le_nhdsSet hz)⟩

lemma patch_at (hu : IsOpen U) (hx : x ∈ U) : ∃ A : Patch n U, x ∈ A.core := by
  have hs := mem_chart_source (E n) x
  obtain ⟨b,hb,h₁,h₀⟩ := cutoff n (hu.inter (chart n x).open_source) ⟨hx,hs⟩
  let g (y : X) := b y • chart n x y
  have hg (z : X) (hz : z ∉ U ∩ (chart n x).source) : ∀ᶠ y in 𝓝 z, g y = 0 := by
    filter_upwards [h₀ z hz] with y hy
    simp only [g,hy,zero_smul]
  have hd : ContMDiff (𝓡 n) (𝓡 n) ∞ g := by
    intro z
    by_cases hz : z ∈ U ∩ (chart n x).source
    · exact (hb z).smul (contMDiffOn_chart.contMDiffAt ((chart n x).open_source.mem_nhds hz.2))
    exact contMDiffAt_const.congr_of_eventuallyEq (hg z hz)
  refine ⟨⟨x,g,hd,fun z hz => hg z (fun h => hz h.1)⟩,hs,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [h₁] with y hy
  exact show g y = chart n x y by simp only [g,hy,one_smul]

lemma patch_cover (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ J : Finset (Patch n U), K ⊆ ⋃ i : J, i.val.core := by
  obtain ⟨J,hj⟩ := hk.elim_finite_subcover (fun A : Patch n U => A.core) Patch.open_core
    (fun _ hx => mem_iUnion.mpr (patch_at hu (hs hx)))
  refine ⟨J,fun x hx => ?_⟩
  obtain ⟨A,hA,ha⟩ := mem_iUnion₂.mp (hj hx)
  exact mem_iUnion.mpr ⟨⟨A,hA⟩,ha⟩

end TwoLink.External.Morse
