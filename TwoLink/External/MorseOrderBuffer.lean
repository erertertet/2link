module

public import TwoLink.External.MorseOrderMotion

/-!
# A compact buffer for cutoffs in signed quadratic coordinates
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

open Real Hyperbola

lemma Descends.negative (L : Direction n f x) {b : X → ℝ} {g : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ g) (hm : Antitone g) (he : ∀ᶠ t in 𝓝 (0:ℝ), b (L.path t) = g t) :
    Descends n f b x :=
  ⟨L,_,hm.deriv_nonpos,((hs.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq he⟩

def rise (d t : ℝ) := smoothTransition ((t-d)/d)

lemma rise_smooth (d : ℝ) : ContDiff ℝ ∞ (rise d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

variable {d t : ℝ}

lemma rise_mono (hd : 0 < d) : Monotone (rise d) :=
  fun _ _ h => smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub h le_rfl) hd.le)

lemma rise_bound (d t : ℝ) : rise d t ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma rise_zero (hd : 0 < d) (h : t ≤ d) : rise d t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)

lemma rise_one (hd : 0 < d) (h : 2*d ≤ t) : rise d t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

namespace Normal

variable (N : Normal n f x)

def buffer (d : ℝ) := N.e.symm '' block N.index (n-N.index) (4*d)

lemma buffer_compact (hd : N.Fits (4*d)) : IsCompact (N.buffer d) :=
  (block_compact _ _ hd.1).image_of_continuousOn
    (N.e.symm.contMDiffOn_toFun.continuousOn.mono hd.2)

lemma buffer_subset (hd : N.Fits (4*d)) : N.buffer d ⊆ N.e.source := by
  rintro _ ⟨z,hz,rfl⟩
  exact N.e.map_target (hd.2 hz)

lemma buffered (hy : y ∈ N.e.source)
    (hu : ‖(N.e y).1‖^2 ≤ 3*d) (hv : ‖(N.e y).2‖^2 ≤ 3*d) : y ∈ N.buffer d := by
  refine ⟨N.e y,⟨?_,?_⟩,N.e.left_inv hy⟩
  · rw [height,abs_le]
    constructor <;> linarith [sq_nonneg ‖(N.e y).1‖,sq_nonneg ‖(N.e y).2‖]
  rw [width]
  nlinarith [mul_le_mul hu hv (sq_nonneg _) ((sq_nonneg _).trans hu)]

lemma buffered_top (hy : y ∈ N.e.source) (hl : f x-2*d ≤ f y)
    (hv : ‖(N.e y).2‖^2 ≤ d) : y ∈ N.buffer d := by
  have hh := N.chart_height hy
  rw [height] at hh
  apply N.buffered hy <;> linarith [sq_nonneg ‖(N.e y).2‖]

lemma buffered_bottom (hy : y ∈ N.e.source) (hh : f y ≤ f x+2*d)
    (hu : ‖(N.e y).1‖^2 ≤ d) : y ∈ N.buffer d := by
  have h := N.chart_height hy
  rw [height] at h
  apply N.buffered hy <;> linarith [sq_nonneg ‖(N.e y).1‖]

lemma read_smooth (hy : y ∈ N.e.source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ,ModelSpace n N.index) ∞ N.e y :=
  N.e.contMDiffOn_toFun.contMDiffAt (N.e.open_source.mem_nhds hy)

lemma upper_norm (hy : y ∈ N.e.source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun z => ‖(N.e z).2‖^2) y :=
  (contDiff_snd.norm_sq ℝ).contDiffAt.contMDiffAt.comp y (N.read_smooth hy)

lemma lower_smooth {w : ℝ → E N.index} (hw : ContDiff ℝ ∞ w)
    (hf : Smooth n f) (hy : y ∈ N.e.source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun z => ‖(N.e z).1-w (f z)‖^2) y := by
  have hs := (contDiffAt_fst.contMDiffAt.comp y (N.read_smooth hy)).sub
    ((hw.contMDiff.comp hf) y)
  exact (contDiff_id.norm_sq ℝ).contDiffAt.contMDiffAt.comp y hs

end Normal
end TwoLink.External.Morse
