module

public import TwoLink.External.MorseReduction
public import TwoLink.External.MorseSigns

/-!
# Morse lemma on a smooth manifold

An invertible Hessian in any one smooth chart gives a local
diffeomorphism to a pair of Euclidean spaces, carrying the
function to its value minus and plus squared norms.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {n : ℕ}

def translate (a : E n) : PartialDiffeomorph (𝓡 n) (𝓡 n) (E n) (E n) ∞ :=
  ⟨(Homeomorph.subRight a).toPartialEquiv,isOpen_univ,isOpen_univ,
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn,
    (contDiff_id.add contDiff_const).contMDiff.contMDiffOn⟩

theorem euclidean {f : E n → ℝ} {a : E n}
    (hs : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ f y)
    (hc : fderiv ℝ f a = 0) (hn : Surjective (Taylor.hessian f a)) :
    ∃ k ≤ n, ∃ d : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,ModelSpace n k) (E n) (ModelSpace n k) ∞,
      a ∈ d.source ∧ d a = 0 ∧ ∀ z ∈ d.source, f z = f a + ‖(d z).2‖^2 - ‖(d z).1‖^2 := by
  obtain ⟨B,e,hb,he,he₀,hd,hi,hq⟩ := reduction hs hc hn
  obtain ⟨k,hk,L,hL⟩ := diagonalize B hb
  let S := {x | f (a+x) = f a + B (e x) (e x)}
  have hm : (0 : E n) ∈ interior S := mem_interior_iff_mem_nhds.mpr hq
  let r : PartialDiffeomorph (𝓡 n) (𝓡 n) (E n) (E n) ∞ :=
    ⟨(e.restr S).toPartialEquiv,(e.restr S).open_source,(e.restr S).open_target,
      contMDiffOn_iff_contDiffOn.mpr (hd.mono inter_subset_left),
      contMDiffOn_iff_contDiffOn.mpr (hi.mono inter_subset_left)⟩
  let l : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,ModelSpace n k) (E n) (ModelSpace n k) ∞ :=
    ⟨L.toHomeomorph.toPartialEquiv,isOpen_univ,isOpen_univ,
      L.contDiff.contMDiff.contMDiffOn,L.symm.contDiff.contMDiff.contMDiffOn⟩
  refine ⟨k,hk,((translate a).trans r).trans l,⟨⟨mem_univ _,?_⟩,mem_univ _⟩,?_,?_⟩
  · change a-a ∈ e.source ∩ interior S
    rw [sub_self]
    exact ⟨he,hm⟩
  · change L (e (a-a)) = 0
    rw [sub_self,he₀,map_zero]
  intro z hz
  have h : f (a+(z-a)) = f a + B (e (z-a)) (e (z-a)) := interior_subset hz.1.2.2
  rw [add_sub_cancel,hL,← add_sub_assoc] at h
  exact h

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X] [IsManifold (𝓡 n) ∞ X]
    {f : X → ℝ} {x : X}

theorem Nondegenerate.normal (h : Nondegenerate n f x) (hf : Smooth n f) (hc : Critical n f x) :
    Nonempty (Normal n f x) := by
  obtain ⟨p,hp,hn⟩ := h
  let c := chart n p
  have hs : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (f ∘ c.symm) z :=
    (c.open_target.eventually_mem (c.map_source hp)).mono fun _ hz => local_smooth hf hz
  obtain ⟨k,hk,d,hd,hd₀,hf'⟩ := euclidean hs ((critical_iff hf hp).mp hc) hn
  let a : PartialDiffeomorph (𝓡 n) (𝓡 n) X (E n) ∞ :=
    ⟨c.toPartialEquiv,c.open_source,c.open_target,contMDiffOn_chart,contMDiffOn_chart_symm⟩
  refine ⟨⟨k,hk,a.trans d,⟨hp,hd⟩,hd₀,?_⟩⟩
  intro z hz
  have he := hf' (c z) hz.2
  rw [comp_apply,comp_apply,c.left_inv hp,c.left_inv hz.1] at he
  exact he

end TwoLink.External.Morse
