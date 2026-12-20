module

public import TwoLink.External.EngulfHomKernel
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic scalar perturbations for a one-parameter family of plates

Normalize a nonzero horizontal vector by one of its nonzero components.
For a two-dimensional plate there is just one free component left. Thus
the exceptional perturbations are images of sets of dimension at most four
in a five-dimensional space.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Function Filter Metric
open scoped ContDiff Manifold

variable {p : ℕ} {K : Set (E p × ℝ)}
  {g : E p × ℝ → E 5} {a : E p × ℝ → ℝ}

namespace Directions

def line (i : Fin p) (t : ℝ) : E p :=
  WithLp.toLp 2 fun j => if j = i then 1 else t

lemma line_smooth (i : Fin p) : ContDiff ℝ 1 (line i) := by
  apply (contDiff_piLp 2).mpr
  intro j
  by_cases h : j = i
  · simp only [line,WithLp.ofLp_toLp,ite_eq_left h]
    exact contDiff_const
  · simp only [line,WithLp.ofLp_toLp,ite_eq_right h]
    exact contDiff_id

lemma line_cover (hp : p ≤ 2) {u : E p} {i : Fin p} (hi : u i = 1) :
    ∃ t : ℝ, line i t = u := by
  by_cases h : ∃ j, j ≠ i
  · obtain ⟨j,hj⟩ := h
    refine ⟨u j,?_⟩
    ext k
    by_cases hk : k = i
    · simp [line,hk,hi]
    have he : k = j := by omega
    simp [line,he,hj]
  · refine ⟨0,?_⟩
    ext k
    have hk : k = i := not_not.mp fun hk => h ⟨k,hk⟩
    simp [line,hk,hi]

def ratio {D : Type} (S : Set D) (v : D → E 5) (b : D → ℝ) :=
  (fun q => (b q)⁻¹ • v q) '' {q | q ∈ S ∧ b q ≠ 0}

def bad (K : Set (E p × ℝ)) (g : E p × ℝ → E 5) (a : E p × ℝ → ℝ) (i : Fin p) :=
  ratio (K ×ˢ (univ : Set ℝ))
    (fun q => - fderiv ℝ g q.1 (line i q.2,0))
    (fun q => fderiv ℝ a q.1 (line i q.2,0))

lemma ratio_dim (hp : p ≤ 2) {S : Set ((E p × ℝ) × ℝ)}
    {v : (E p × ℝ) × ℝ → E 5} {b : (E p × ℝ) × ℝ → ℝ}
    (hv : ∀ q ∈ S, ContDiffAt ℝ 1 v q) (hb : ∀ q ∈ S, ContDiffAt ℝ 1 b q) :
    dimH (ratio S v b) ≤ 4 := by
  have h : DifferentiableOn ℝ (fun q => (b q)⁻¹ • v q) {q | q ∈ S ∧ b q ≠ 0} :=
    fun q hq => (((hb q hq.1).inv hq.2).smul (hv q hq.1)).differentiableAt
      one_ne_zero |>.differentiableWithinAt
  apply h.dimH_image_le.trans
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,Module.finrank_prod,
    finrank_euclideanSpace_fin,Module.finrank_self]
  exact_mod_cast (show p + 1 + 1 ≤ 4 by omega)

lemma bad_dim (hp : p ≤ 2) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (ha : ContDiff ℝ ∞ a) (i : Fin p) :
    dimH (bad K g a i) ≤ 4 := by
  have hu : ContDiff ℝ 1 (fun q : (E p × ℝ) × ℝ => (line i q.2, (0:ℝ))) :=
    ((line_smooth i).comp contDiff_snd).prodMk contDiff_const
  apply ratio_dim hp
  · intro q hq
    exact ((((hg _ hq.1).fderiv_right (m := 1) (by simp)).comp q
      contDiffAt_fst).clm_apply hu.contDiffAt).neg
  · intro q _
    exact (((ha.contDiffAt.fderiv_right (m := 1) (by simp)).comp q
      contDiffAt_fst).clm_apply hu.contDiffAt)

lemma mem_bad (hp : p ≤ 2) {z : E p × ℝ} (hz : z ∈ K) {v : E 5} {w : E p}
    (he : fderiv ℝ g z (w,0) + fderiv ℝ a z (w,0) • v = 0)
    (hn : fderiv ℝ a z (w,0) ≠ 0) : v ∈ ⋃ i, bad K g a i := by
  have hw : ∃ i, w i ≠ 0 := by
    by_contra! h
    have hw0 : w = 0 := by ext i; exact h i
    subst w
    exact hn (map_zero _)
  obtain ⟨i,hi⟩ := hw
  let c := (w i)⁻¹
  obtain ⟨t,ht⟩ := line_cover hp (u := c • w) (i := i) (by simp [c,hi])
  have hu : (line i t,(0:ℝ)) = c • (w,0) := by rw [ht,Prod.smul_mk,smul_zero]
  have hd : fderiv ℝ a z (line i t,0) ≠ 0 := by
    rw [hu,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hi) hn
  have he' : fderiv ℝ a z (line i t,0) • v = -fderiv ℝ g z (line i t,0) := by
    rw [hu,map_smul,map_smul,smul_assoc,eq_neg_of_add_eq_zero_right he,smul_neg]
  refine mem_iUnion.mpr ⟨i,(z,t),⟨⟨hz,mem_univ _⟩,hd⟩,?_⟩
  exact (congrArg ((fderiv ℝ a z (line i t,0))⁻¹ • ·) he'.symm).trans (inv_smul_smul₀ hd _)

end Directions

open Directions

theorem generic_direction (hp : p ≤ 2) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (ha : ContDiff ℝ ∞ a) :
    Dense {v : E 5 | ∀ z ∈ K, ∀ w : E p,
      fderiv ℝ g z (w,0) + fderiv ℝ a z (w,0) • v = 0 → fderiv ℝ a z (w,0) = 0} := by
  have hd : Dense (⋃ i, bad K g a i)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_iUnion,finrank_euclideanSpace_fin]
    exact lt_of_le_of_lt (iSup_le fun i => bad_dim hp hg ha i) (by norm_num)
  apply hd.mono
  intro v hv z hz w he
  exact not_not.mp fun hn => hv (mem_bad hp hz he hn)

end TwoLink.External.Engulf.Sweep
