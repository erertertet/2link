module

public import TwoLink.External.FrameField
public import TwoLink.External.DiskEquator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rotating one vector of a smooth family to a fixed axis

For a sphere of dimension m the union of lines in one smooth family
has Hausdorff dimension at most m + 1. In dimension at least m + 2
this leaves a missing unit vector. Reflection through
the bisecting hyperplanes gives a smooth choice of rotations or
reflections without making local choices of angles.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology InnerProductSpace
open Function Set Filter Metric Manifold Polar

variable {m : ℕ}

abbrev SmoothAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Sphere m → F) (x : Sphere m) := ContMDiffAt (𝓡 m) 𝓘(ℝ,F) ∞ f x

abbrev Smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Sphere m → F) := ContMDiff (𝓡 m) 𝓘(ℝ,F) ∞ f

lemma smooth_clm {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sphere m → D →L[ℝ] F} {x : Sphere m}
    (h : ∀ v, SmoothAt (fun z => f z v) x) : SmoothAt f x := by
  let c := chartAt (E m) x
  have hc : ContMDiffAt (𝓡 m) (𝓡 m) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have hi : ContMDiffAt (𝓡 m) (𝓡 m) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds
      (c.map_source (mem_chart_source _ _)))
  have hf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    have he : SmoothAt (fun z => f z v) (c.symm (c x)) := by
      rw [c.left_inv (mem_chart_source _ _)]
      exact h v
    exact (contMDiffAt_iff_contDiffAt.mp (he.comp _ hi)).contDiffWithinAt
  apply (hf.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with u hu
  exact congrArg f (c.left_inv hu).symm

variable {n : ℕ}

def normalize (z : E n) := ‖z‖⁻¹ • z

lemma normalize_unit {z : E n} (hz : z ≠ 0) : ‖normalize z‖ = 1 := by
  rw [normalize,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma normalize_smooth {z : E n} (hz : z ≠ 0) : ContDiffAt ℝ ∞ normalize z :=
  ((contDiffAt_id.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

def swap (v w : E n) : E n ≃L[ℝ] E n :=
  (ℝ ∙ (v - w))ᗮ.reflection.toContinuousLinearEquiv

lemma swap_apply {v w : E n} (he : ‖v‖ = ‖w‖) : swap v w v = w :=
  Submodule.reflection_sub he

lemma swap_involutive (v w : E n) : (swap v w).symm = swap v w := by
  apply ContinuousLinearEquiv.ext
  funext z
  apply (swap v w).injective
  rw [(swap v w).apply_symm_apply]
  exact ((ℝ ∙ (v - w))ᗮ.reflection_reflection z).symm

lemma swap_smooth {v w : E n} (hne : v ≠ w) (z : E n) :
    ContDiffAt ℝ ∞ (fun u => swap u w z) v := by
  have he : (fun u => swap u w z) =
      (fun u => -((2:ℝ) • ((inner ℝ (u-w) z / ‖u-w‖ ^ 2) • (u-w)) - z)) := by
    ext u : 1
    change (ℝ ∙ (u - w))ᗮ.reflection z = _
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp [two_smul]
  rw [he]
  have h : ContDiffAt ℝ ∞ (fun u => u - w) v := contDiffAt_id.sub contDiffAt_const
  have hd := (h.inner ℝ (contDiffAt_const (c := z))).div
    ((contDiff_norm_sq ℝ).contDiffAt.comp v h)
    (show ‖v-w‖ ^ 2 ≠ 0 from pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  exact (((hd.smul h).const_smul (2:ℝ)).sub contDiffAt_const).neg


def axis (n : ℕ) := stack n (0,1)

lemma axis_unit (n : ℕ) : ‖axis n‖ = 1 := by
  have h : ‖axis n‖ ^ 2 = 1 := by simp [axis,stack_norm_sq]
  nlinarith [norm_nonneg (axis n)]

open GP.Direction in
lemma missing_unit (hn : m + 1 < n) {v : Sphere m → E n} (hv : Smooth v) :
    ∃ a : E n, ‖a‖ = 1 ∧ ∀ x : Sphere m, normalize (v x) ≠ a := by
  let c := GP.Direction.sourceChart (d := m)
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun p : Sphere m => (c p).source) (fun p => (c p).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  let F (p : Sphere m) (u : E m × ℝ) : E n := u.2 • v ((c p).symm u.1)
  let D (p : Sphere m) := (c p).target ×ˢ (univ : Set ℝ)
  have hd (p) : dimH (F p '' D p) ≤ m + 1 := by
    have hf : DifferentiableOn ℝ (F p) (D p) := by
      intro u hu
      have hl := local_smooth (U := univ) (p := p) (fun x _ => hv x)
        (show u.1 ∈ localDomain univ p from ⟨hu.1,mem_univ _⟩)
      exact (differentiableAt_snd.smul ((hl.differentiableAt (by simp)).comp u
        differentiableAt_fst)).differentiableWithinAt
    apply hf.dimH_image_le.trans
    apply (dimH_mono (subset_univ _)).trans
    rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,
      finrank_euclideanSpace_fin,Module.finrank_self]
    norm_num
  let Bad := ⋃ p : I, F p '' D p
  have hh : Dense Badᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply lt_of_le_of_lt (b := (m : ENNReal) + 1)
    · unfold Bad
      rw [dimH_iUnion]
      exact iSup_le fun p => hd p
    · rw [finrank_euclideanSpace_fin]
      exact_mod_cast hn
  obtain ⟨b,hb⟩ := hh.nonempty
  have hline (x : Sphere m) (t : ℝ) : t • v x ≠ b := by
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    intro h
    apply hb
    refine mem_iUnion.mpr
      ⟨⟨p,hp⟩,(c p x,t),⟨(c p).map_source hx,mem_univ _⟩,?_⟩
    simpa [F,(c p).left_inv hx] using h
  let x : Sphere m := ⟨axis m,by simp [axis_unit]⟩
  have hb' : b ≠ 0 := by
    simpa [ne_comm] using hline x 0
  refine ⟨normalize b,normalize_unit hb',fun x he => ?_⟩
  apply hline x (‖b‖ * ‖v x‖⁻¹)
  rw [← smul_smul,show ‖v x‖⁻¹ • v x = normalize b from he,
    normalize,smul_inv_smul₀ (norm_ne_zero_iff.mpr hb')]

theorem straighten (hn : m + 1 < n + 1) {v : Sphere m → E (n+1)} (hv : Smooth v)
    (hnz : ∀ x, v x ≠ 0) :
    ∃ Q : Sphere m → E (n+1) ≃L[ℝ] E (n+1),
      Smooth (fun x => (Q x).toContinuousLinearMap) ∧
      Smooth (fun x => (Q x).symm.toContinuousLinearMap) ∧
      ∀ x, Q x (v x) = ‖v x‖ • axis n := by
  obtain ⟨a,ha,hne⟩ := missing_unit hn hv
  let R (x : Sphere m) := swap (normalize (v x)) a
  let T := swap a (axis n)
  have hR : Smooth (fun x => (R x).toContinuousLinearMap) := by
    intro x
    apply smooth_clm
    intro z
    have hi : SmoothAt (fun y => normalize (v y)) x :=
      (normalize_smooth (hnz x)).contMDiffAt.comp x (hv x)
    change SmoothAt (fun y => swap (normalize (v y)) a z) x
    exact (swap_smooth (hne x) z).contMDiffAt.comp (f := fun y => normalize (v y)) x hi
  refine ⟨fun x => (R x).trans T,?_,?_,?_⟩
  · change Smooth (fun x => T.toContinuousLinearMap.comp (R x).toContinuousLinearMap)
    have ht : Smooth (fun _ : Sphere m => T.toContinuousLinearMap) := contMDiff_const
    exact ht.clm_comp hR
  · have hh : Smooth (fun x => (R x).symm.toContinuousLinearMap) := by
      simpa only [R,swap_involutive] using hR
    change Smooth (fun x => (R x).symm.toContinuousLinearMap.comp T.symm.toContinuousLinearMap)
    have ht : Smooth (fun _ : Sphere m => T.symm.toContinuousLinearMap) := contMDiff_const
    exact hh.clm_comp ht
  · intro x
    have he : R x (normalize (v x)) = a := swap_apply ((normalize_unit (hnz x)).trans ha.symm)
    have ht : T a = axis n := swap_apply (ha.trans (axis_unit n).symm)
    have hv' : v x = ‖v x‖ • normalize (v x) :=
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hnz x)) _).symm
    change T (R x (v x)) = _
    calc
      _ = T (R x (‖v x‖ • normalize (v x))) := congrArg (fun z => T (R x z)) hv'
      _ = _ := by rw [map_smul,he,map_smul,ht]

end TwoLink.External.FrameTube
