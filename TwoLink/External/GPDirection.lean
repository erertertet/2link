module

public import TwoLink.External.NormalForm
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic directions for a scalar perturbation in dimension five

For a smooth map from a two-sphere into a target chart and a scalar
function on the sphere, add a constant vector times that function.
A double point with distinct scalar values determines the vector.
So does any killed tangent vector on which the scalar differential is
nonzero. Both exceptional sets have Hausdorff dimension at most four.
The source points may be restricted to any part of the sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

abbrev S := Sphere 2

/-- Avoid new coincidences and singular directions whenever the scalar
function distinguishes the pair or the tangent vector. -/
def Allowed (U : Set S) (g : S → E 5) (a : S → ℝ) (v : E 5) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, g x + a x • v = g y + a y • v → a x = a y) ∧
    ∀ x ∈ U, ∀ w : TangentSpace (𝓡 2) x,
      mvfderiv (𝓡 2) g x w + mvfderiv (𝓡 2) a x w • v = 0 →
        mvfderiv (𝓡 2) a x w = 0

namespace Direction

abbrev plane := E 2 × E 2

def ratios (D : Set plane) (f : plane → E 5) (b : plane → ℝ) :=
  (fun p => (b p)⁻¹ • f p) '' {p | p ∈ D ∧ b p ≠ 0}

lemma ratios_dim {D : Set plane} {f : plane → E 5} {b : plane → ℝ}
    (hf : ∀ p ∈ D, ContDiffAt ℝ 1 f p) (hb : ∀ p ∈ D, ContDiffAt ℝ 1 b p) :
    dimH (ratios D f b) ≤ 4 := by
  have h : DifferentiableOn ℝ (fun p => (b p)⁻¹ • f p) {p | p ∈ D ∧ b p ≠ 0} :=
    fun p hp => (((hb p hp.1).inv hp.2).smul (hf p hp.1)).differentiableAt
      one_ne_zero |>.differentiableWithinAt
  apply h.dimH_image_le.trans
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,finrank_euclideanSpace_fin]
  norm_num

lemma in_ratios {D : Set plane} {f : plane → E 5} {b : plane → ℝ} {p : plane}
    (hp : p ∈ D) {v : E 5} (he : b p • v = f p) (hn : b p ≠ 0) :
    v ∈ ratios D f b := by
  refine ⟨p,⟨hp,hn⟩,?_⟩
  exact (congrArg ((b p)⁻¹ • ·) he.symm).trans (inv_smul_smul₀ hn _)

abbrev chart (p : S) := chartAt (E 2) p

def localDomain (U : Set S) (p : S) :=
  (chart p).target ∩ (chart p).symm ⁻¹' U

lemma local_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : S → F}
    {U : Set S} (hg : ∀ x ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ g x) {p : S} {u : E 2}
    (hu : u ∈ localDomain U p) : ContDiffAt ℝ ∞ (g ∘ (chart p).symm) u :=
  contMDiffAt_iff_contDiffAt.mp ((hg _ hu.2).comp u
    (contMDiffOn_chart_symm.contMDiffAt ((chart p).open_target.mem_nhds hu.1)))

variable (U : Set S) (g : S → E 5) (a : S → ℝ)

def secant (p q : S) :=
  ratios (localDomain U p ×ˢ localDomain U q)
    (fun z => g ((chart q).symm z.2) - g ((chart p).symm z.1))
    (fun z => a ((chart p).symm z.1) - a ((chart q).symm z.2))

def tangent (p : S) :=
  ratios (localDomain U p ×ˢ univ)
    (fun z => -fderiv ℝ (g ∘ (chart p).symm) z.1 z.2)
    (fun z => fderiv ℝ (a ∘ (chart p).symm) z.1 z.2)

variable {U g a}

lemma secant_dim (hg : ∀ x ∈ U, ContMDiffAt (𝓡 2) (𝓡 5) ∞ g x)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) (p q : S) : dimH (secant U g a p q) ≤ 4 := by
  refine ratios_dim ?_ ?_
  · intro z hz
    exact (((local_smooth hg hz.2).comp z contDiffAt_snd).sub
      ((local_smooth hg hz.1).comp z contDiffAt_fst)).of_le (by simp)
  · intro z hz
    exact (((local_smooth (fun x _ => ha x) hz.1).comp z contDiffAt_fst).sub
      ((local_smooth (fun x _ => ha x) hz.2).comp z contDiffAt_snd)).of_le (by simp)

lemma tangent_dim (hg : ∀ x ∈ U, ContMDiffAt (𝓡 2) (𝓡 5) ∞ g x)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) (p : S) : dimH (tangent U g a p) ≤ 4 := by
  refine ratios_dim ?_ ?_
  · intro z hz
    exact ((((local_smooth hg hz.1).fderiv_right (m := 1) (by simp)).comp z
      contDiffAt_fst).clm_apply contDiffAt_snd).neg
  · intro z hz
    exact (((local_smooth (fun x _ => ha x) hz.1).fderiv_right (m := 1) (by simp)).comp z
      contDiffAt_fst).clm_apply contDiffAt_snd


lemma secant_ne {p q : S} {x y : S} (hx : x ∈ U) (hy : y ∈ U)
    (hp : x ∈ (chart p).source) (hq : y ∈ (chart q).source)
    {v : E 5} (hv : v ∉ secant U g a p q) (he : g x + a x • v = g y + a y • v) :
    a x = a y := by
  by_contra hne
  apply hv
  apply in_ratios (p := (chart p x,chart q y))
  · exact ⟨⟨(chart p).map_source hp,by simpa [(chart p).left_inv hp] using hx⟩,
      ⟨(chart q).map_source hq,by simpa [(chart q).left_inv hq] using hy⟩⟩
  · simp only [(chart p).left_inv hp,(chart q).left_inv hq,sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (g x),he,add_comm])
  · simp only [(chart p).left_inv hp,(chart q).left_inv hq]
    exact sub_ne_zero.mpr hne

lemma chart_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S → F}
    {p : S} {u : E 2} (hu : u ∈ (chart p).target)
    (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f ((chart p).symm u))
    (w : TangentSpace (𝓡 2) u) :
    fderiv ℝ (f ∘ (chart p).symm) u ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u) w) =
      mvfderiv (𝓡 2) f ((chart p).symm u) (mfderiv (𝓡 2) (𝓡 2) (chart p).symm u w) := by
  have hd : OpenPartialHomeomorph.MDifferentiable (𝓡 2) (𝓡 2) (chart p).symm :=
    (mdifferentiable_chart p).symm
  have he := mvfderiv_comp u (f := (chart p).symm)
    (hf.mdifferentiableAt (by simp)) (hd.mdifferentiableAt hu)
  rw [mvfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he w

lemma tangent_ne (hg : ∀ x ∈ U, ContMDiffAt (𝓡 2) (𝓡 5) ∞ g x)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) {p : S} {x : S} (hx : x ∈ U)
    (hp : x ∈ (chart p).source) {v : E 5} (hv : v ∉ tangent U g a p) :
    ∀ w : TangentSpace (𝓡 2) x,
      mvfderiv (𝓡 2) g x w + mvfderiv (𝓡 2) a x w • v = 0 →
        mvfderiv (𝓡 2) a x w = 0 := by
  have hu : chart p x ∈ localDomain U p :=
    ⟨(chart p).map_source hp,by simpa [(chart p).left_inv hp] using hx⟩
  rw [← (chart p).left_inv hp]
  intro w he
  have hd : OpenPartialHomeomorph.MDifferentiable (𝓡 2) (𝓡 2) (chart p).symm :=
    (mdifferentiable_chart p).symm
  obtain ⟨w',rfl⟩ := (hd.mfderiv_bijective hu.1).2 w
  by_contra hne
  apply hv
  apply in_ratios (p := (chart p x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart p x)) w'))
  · exact ⟨hu,mem_univ _⟩
  · rw [chart_deriv hu.1 (ha _),chart_deriv hu.1 (hg _ hu.2)]
    exact eq_neg_of_add_eq_zero_right he
  · rw [chart_deriv hu.1 (ha _)]
    exact hne

end Direction


open Direction

theorem allowed_dense {U : Set S} {g : S → E 5} {a : S → ℝ}
    (hg : ∀ x ∈ U, ContMDiffAt (𝓡 2) (𝓡 5) ∞ g x)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) : Dense {v | Allowed U g a v} := by
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S => (chart p).source) (fun p => (chart p).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  have hc (x : S) : ∃ p : I, x ∈ (chart p.val).source := by
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    exact ⟨⟨p,hp⟩,hx⟩
  let Bad := ⋃ p : I, tangent U g a p.val ∪ ⋃ q : I, secant U g a p.val q.val
  have hd : Dense Badᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply lt_of_le_of_lt (b := 4) _ (by rw [finrank_euclideanSpace_fin]; norm_num)
    unfold Bad
    rw [dimH_iUnion]
    refine iSup_le fun p => ?_
    rw [dimH_union,dimH_iUnion]
    exact max_le (tangent_dim hg ha _) (iSup_le fun q => secant_dim hg ha _ _)
  apply hd.mono
  intro v hv
  refine ⟨?_,?_⟩
  · intro x hx y hy
    obtain ⟨p,hp⟩ := hc x
    obtain ⟨q,hq⟩ := hc y
    exact secant_ne hx hy hp hq fun h =>
      hv (mem_iUnion.mpr ⟨p,Or.inr (mem_iUnion.mpr ⟨q,h⟩)⟩)
  · intro x hx
    obtain ⟨p,hp⟩ := hc x
    exact tangent_ne hg ha hx hp fun h => hv (mem_iUnion.mpr ⟨p,Or.inl h⟩)

end TwoLink.External.GP
