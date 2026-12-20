module

public import TwoLink.External.ConnectLevel

/-!
# Restoring the fixed radial collar after a handle insertion

Precompose the modified marking by dilation by two. This moves the
changed region inside radius one half and leaves the original boundary
marking intact. The regular levels are the corresponding inverse images.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Modification

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach SurgerySpace

variable {m : ℕ} {L : TwoLink m} {M : Trace L}

def stretch : E 5 ≃L[ℝ] E 5 :=
  (LinearEquiv.smulOfUnit (Units.mk0 (2:ℝ) (by norm_num))).toContinuousLinearEquiv

lemma stretch_eq (z : E 5) : stretch z = (2:ℝ) • z := rfl

lemma stretch_norm (z : E 5) : ‖stretch z‖ = 2 * ‖z‖ := by
  rw [stretch_eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

lemma stretch_unit {z : E 5} (hz : z ≠ 0) : unit (stretch z) = unit z := by
  have hp := norm_pos_iff.mpr hz
  have he : stretch z = (2 * ‖z‖) • (unit z).val := by
    rw [stretch_eq,unit_val hz,← smul_smul,smul_inv_smul₀ hp.ne']
  rw [he,unit_smul _ (by positivity)]

variable (R : M.Modification)

def scaleLevel (i : Fin m) : RegularLevel (E 5) (E 2) (E 3) where
  dim := (R.level i).dim
  U := stretch ⁻¹' (R.level i).U
  g := (R.level i).g ∘ stretch
  opened := (R.level i).opened.preimage stretch.continuous
  smooth := (R.level i).smooth.comp stretch.contDiff.contDiffOn (mapsTo_preimage _ _)
  regular z hz he := by
    have h := (R.level i).smooth.contDiffAt ((R.level i).opened.mem_nhds hz)
    rw [fderiv_comp z (h.differentiableAt (by simp)) stretch.differentiableAt,
      stretch.fderiv]
    exact ((R.level i).regular _ hz he).comp stretch.surjective

def map : C(E 5,Y M.a) := R.f.comp ⟨stretch,stretch.continuous⟩

lemma scale_fibre (i : Fin m) (z : E 5) :
    z ∈ (R.scaleLevel i).locus ↔ R.map z = center M.a i := R.level_fibre i (stretch z)

lemma scale_compact (i : Fin m) :
    IsCompact ((R.scaleLevel i).locus ∩ closedBall 0 1) := by
  have he : (R.scaleLevel i).locus = R.map ⁻¹' {center M.a i} := Set.ext (R.scale_fibre i)
  rw [he]
  exact (isCompact_closedBall _ _).inter_left ((center_closed M.a i).preimage R.map.continuous)

lemma scale_collar (i : Fin m) (z : E 5) (hz : 3/4 < ‖z‖) (v : E 2) (hv : ‖v‖ < 1) :
    z ∈ (R.scaleLevel i).U ∧ (R.scaleLevel i).g z = v ↔ ∃ p, unit z = M.T.tubeMap i (p,v) := by
  have hn : 1 ≤ ‖stretch z‖ := by rw [stretch_norm];linarith
  change stretch z ∈ (R.level i).U ∧ (R.level i).g (stretch z) = v ↔ _
  rw [R.level_collar hn hv,stretch_unit (norm_pos_iff.mp (by linarith : 0 < ‖z‖))]

lemma ray (h : M.Marked) (y : Sphere 4) (t : ℝ) (ht : 3/4 < t) :
    R.map (t • y.val) = M.f y.val := by
  have hn : 9/10 ≤ ‖stretch (t • y.val)‖ := by
    rw [stretch_norm,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t),
      norm_eq_of_mem_sphere,mul_one]
    linarith
  change R.f (stretch (t • y.val)) = _
  rw [R.outer _ hn,stretch_eq,smul_smul]
  exact h.radial _ _ (by linarith)

lemma boundary (h : M.Marked) (y : Sphere 4) : R.map y.val = M.f y.val := by
  simpa using R.ray h y 1 (by norm_num)

def restore (h : M.Marked) : Trace L where
  x := M.x
  T := M.T
  smooth := M.smooth
  P := R.scaleLevel
  compact := R.scale_compact
  separated _ _ hij := (R.separated hij).preimage stretch
  small _ _ hz := R.level_small hz
  collar := R.scale_collar
  a := M.a
  f := R.map
  fibre := R.scale_fibre
  value _ _ hz := R.level_value hz
  marked j k he := M.marked j k (fun y => (he y).trans (R.boundary h y.val))

theorem restore_marked (h : M.Marked) : (R.restore h).Marked := by
  constructor
  · let N := R.restore h
    let g : C(L.Complement,Off M.a) := N.mapOff.comp N.inclusion
    have he : g = M.mapOff.comp M.inclusion :=
      ContinuousMap.ext fun y => Subtype.ext (R.boundary h y.val)
    change Surjective (FundamentalGroup.map g M.x)
    rw [he]
    exact h.onto
  exact fun y t ht => (R.ray h y t ht).trans (R.boundary h y).symm

end TwoLink.External.Meridian.Trace.Modification
