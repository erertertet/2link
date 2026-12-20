module

public import TwoLink.External.UncapGerm

/-!
# A punctured chart agreeing with the incoming cap

Stereographic projection gives a smooth injective map away from any
chosen pole of a standard sphere. Composing with a Euclidean motion
makes the chart agree exactly with the cap near the cap center.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold Polar Ambient CapEnds
open scoped ContDiff Manifold

variable {V : Cobordism (Sphere 4)} {C : Capped V} {p : C.W}

structure Patch (C : Capped V) (p : C.W) where
  chart : C.W → E 5
  smooth : ∀ y, y ≠ p → ContMDiffAt (𝓡 5) (𝓡 5) ∞ chart y
  immersion : ∀ y, y ≠ p → IsDiffImmersionAt (𝓡 5) (𝓡 5) chart y
  inj : InjOn chart {p}ᶜ

structure Straight (C : Capped V) (p : C.W) extends Patch C p where
  radius : ℝ
  positive : 0 < radius
  bound : radius < 1
  agree : ∀ z, ‖z‖ ≤ radius → chart (C.cap z) = z

def poleChart (a : Sphere 5) := chartAt (E 5) (-a)

lemma pole_source (a : Sphere 5) : (poleChart a).source = {a}ᶜ := by
  let : Fact (Module.finrank ℝ (E (5+1)) = 5+1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 5 (- -a)).source = _
  rw [stereographic'_source,neg_neg]

def standard (C : Capped V) (p : C.W) (e : C.W ≃ₘ⟮𝓡 5,𝓡 5⟯ Sphere 5) : Patch C p where
  chart := poleChart (e p) ∘ e
  smooth y hy := by
    have hx : e y ∈ (poleChart (e p)).source := by rw [pole_source]; exact e.injective.ne hy
    have h : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (poleChart (e p)) (e y) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-(e p))) hx
    exact h.comp y (e.contMDiff y)
  immersion y hy := by
    have hx : e y ∈ (poleChart (e p)).source := by rw [pole_source]; exact e.injective.ne hy
    have h : OpenPartialHomeomorph.MDifferentiable (𝓡 5) (𝓡 5) (poleChart (e p)) :=
      mdifferentiable_chart _
    exact (IsDiffImmersionAt.of_injective_of_finiteDimensional (h.mfderiv_injective hx)).comp
      ((e.isLocalDiffeomorph y).isDiffImmersionAt (by simp))
  inj := by
    intro x hx y hy h
    apply e.injective
    apply (poleChart (e p)).injOn _ _ h
    · rw [pole_source]; exact e.injective.ne hx
    · rw [pole_source]; exact e.injective.ne hy

theorem straighten (P : Patch C p) (hp : C.cap 0 ≠ p) : Nonempty (Straight C p) := by
  let := C.hausdorff
  let U := C.cap ⁻¹' {p}ᶜ
  have hU : U ∈ 𝓝 0 :=
    (isClosed_singleton.isOpen_compl.preimage C.capOpen.continuous).mem_nhds hp
  have hs : ContDiffOn ℝ ∞ (P.chart ∘ C.cap) U := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      ((P.smooth _ hz).comp z (C.capLocal z).contMDiffAt)).contDiffWithinAt
  have hi := injective_of_immersion
    ((P.immersion _ hp).comp ((C.capLocal 0).isDiffImmersionAt (by simp)))
  obtain ⟨A,hA⟩ := extend hU hs hi
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp hA
  let a := min r (1/2)
  have ha : 0 < a := lt_min hr (by norm_num)
  have hb : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let B := A.symm
  refine ⟨⟨⟨B.map ∘ P.chart,?_,?_,?_⟩,a,ha,hb,?_⟩⟩
  · intro y hy
    exact B.smooth.contDiffAt.contMDiffAt.comp y (P.smooth y hy)
  · intro y hy
    exact (immersion_of_injective (B.derivative _)).comp (P.immersion y hy)
  · intro x hx y hy h
    exact P.inj hx hy (B.map.injective h)
  · intro z hz
    have h : A.map z = P.chart (C.cap z) := he (mem_closedBall.mpr (by
      rw [dist_zero_right]; exact hz.trans (min_le_left _ _)))
    change A.map.symm (P.chart (C.cap z)) = z
    rw [← h,A.map.symm_apply_apply]

end TwoLink.External.Uncap
