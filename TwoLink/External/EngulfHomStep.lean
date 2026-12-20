module

public import TwoLink.External.EngulfHomDirections

/-!
# A local perturbation preserving injectivity of the time-slice derivatives

Insert one coordinate of the plate, times a cutoff and a small constant
vector, into the coordinate expression for the homotopy. This can only
shrink the horizontal kernel. On the core of the patch, every surviving
kernel vector has zero in the chosen coordinate.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep.Patch

open Set Topology Function Filter
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] {p : ℕ}
  (P : Patch (E p × ℝ) X) {H : E p × ℝ → X} {Ω : Set ((E p × ℝ) × X)}

def test (i : Fin p) (z : E p × ℝ) := P.b z * z.1 i

lemma test_smooth (i : Fin p) : ContDiff ℝ ∞ (P.test i) :=
  P.smooth.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst)

lemma test_deriv (i : Fin p) {z : E p × ℝ} (hz : z ∈ P.core) (w : E p) :
    fderiv ℝ (P.test i) z (w,0) = w i := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ (E p) ℝ)
  have he : P.test i =ᶠ[𝓝 z] L := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
    change P.b y = 1 at hy
    change P.b y * y.1 i = y.1 i
    rw [hy,one_mul]
  rw [he.fderiv_eq,L.fderiv]
  rfl

lemma coord_germ (h : Continuous H) (hc : Meets P.constraint H) {z : E p × ℝ}
    (hz : z ∈ P.K) : H =ᶠ[𝓝 z] P.cell.map ∘ P.coord H := by
  filter_upwards [(P.cell.open_range.preimage h).mem_nhds (hc z hz)] with y hy
  exact (P.cell.right hy).symm

theorem perturb (hp : p ≤ 2) (i : Fin p)
    (h : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ H) (hc : Meets P.constraint H)
    (ho : IsOpen Ω) (hm : Meets Ω H) :
    ∃ G : E p × ℝ → X, ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ G ∧ Meets Ω G ∧
      EqOn G H P.Kᶜ ∧ ∀ z w, Lost G z w → Lost H z w ∧ (z ∈ P.core → w i = 0) := by
  obtain ⟨δ,hδ,ht⟩ := P.tolerance h.continuous hc ho hm
  have ha := P.test_smooth i
  have hg (z : E p × ℝ) (hz : z ∈ P.K) := P.coord_smooth hc hz (h z)
  obtain ⟨B,hB⟩ := P.compact.exists_bound_of_continuousOn ha.continuous.continuousOn
  have hb : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨v,hv,hd⟩ := (generic_direction hp hg ha).exists_dist_lt 0 (div_pos hδ hb)
  rw [dist_zero_left,lt_div_iff₀ hb,mul_comm] at hd
  let u (z : E p × ℝ) := P.test i z • v
  have hu : ContDiff ℝ ∞ u := ha.smul contDiff_const
  have hu₀ (z : E p × ℝ) (hz : z ∉ P.K) : u z = 0 := by simp [u,test,P.vanishes z hz]
  have huδ (z : E p × ℝ) (hz : z ∈ P.K) : ‖u z‖ < δ := by
    rw [show u z = P.test i z • v from rfl,norm_smul]
    exact (mul_le_mul_of_nonneg_right ((hB z hz).trans (le_max_left _ _)) (norm_nonneg _)).trans_lt hd
  refine ⟨P.shift H u,?_,ht u hu₀ huδ,fun z hz => P.shift_out (hu₀ z hz),?_⟩
  · intro z
    by_cases hz : z ∈ P.K
    · exact ((P.cell.regular _).contMDiffAt.comp z
        ((hg z hz).add hu.contDiffAt).contMDiffAt).congr_of_eventuallyEq
          (P.shift_germ h.continuous hc hz u)
    exact (h z).congr_of_eventuallyEq (P.off_germ hz hu₀)
  · intro z w hw
    by_cases hz : z ∈ P.K
    · have dg := (hg z hz).differentiableAt (by simp)
      have du := ((ha.differentiable (by simp)) z).hasFDerivAt.smul_const v
      have he := (lost_in_cell P.cell ((hg z hz).add hu.contDiffAt)
        (P.shift_germ h.continuous hc hz u)).mp hw
      change fderiv ℝ (P.coord H + fun y => P.test i y • v) z (w,0) = 0 at he
      rw [fderiv_add dg du.differentiableAt,du.fderiv] at he
      change fderiv ℝ (P.coord H) z (w,0) + fderiv ℝ (P.test i) z (w,0) • v = 0 at he
      have hz' := hv z hz w he
      rw [hz',zero_smul,add_zero] at he
      refine ⟨(lost_in_cell P.cell (hg z hz) (P.coord_germ h.continuous hc hz)).mpr he,?_⟩
      exact fun hx => (P.test_deriv i hx w).symm.trans hz'
    exact ⟨(lost_congr (P.off_germ hz hu₀)).mp hw,fun hx => (hz (P.core_sub hx)).elim⟩

end TwoLink.External.Engulf.Sweep.Patch
