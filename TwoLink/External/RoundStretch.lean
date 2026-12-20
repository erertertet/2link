module

public import TwoLink.External.RoundRadius
public import TwoLink.External.CurveLocal

/-!
# Radial coordinates away from the rounded core

The strictly increasing radius carries the punctured meridian disk
onto the region of radii greater than one half. Applying the polar
exchange with this new radius gives the local coordinate comparison.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Round

open Set Function Filter Topology Manifold Metric SurgerySpace NormalForm
open scoped Topology Manifold ContDiff

lemma r_local {t : ℝ} (ht : 0 < t) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ r t := by
  apply Curve.local_of_mfderiv rfl (by simp [ModelWithCorners.IsInteriorPoint])
    (by simp [ModelWithCorners.IsInteriorPoint]) (Eventually.of_forall smooth.contMDiff)
  rw [mfderiv_eq_fderiv,(smooth.differentiable (by simp) _).hasDerivAt.hasFDerivAt.fderiv]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (r t)).symm.injective.comp
    ((smul_left_injective ℝ (slope ht).ne').comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective)

lemma r_range {s : ℝ} (hs : 1/2 < s) : ∃ t : ℝ, 0 < t ∧ r t = s := by
  rcases le_or_gt 1 s with h|h
  · exact ⟨s,by linarith,ge_one h⟩
  have h' : s ∈ Icc (r 0) (r 1) := by rw [zero,ge_one le_rfl];exact ⟨hs.le,h.le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one smooth.continuous.continuousOn h'
  exact ⟨t,ht.1.lt_of_ne (by rintro rfl;rw [zero] at he;linarith),he⟩

lemma radius_gt {z : E 2} (h : 1 < radius z) : 1 < ‖z‖ := by
  contrapose! h
  exact (mono.monotoneOn (norm_nonneg _) (show (1:ℝ) ∈ Ici 0 from zero_le_one)
    h).trans_eq (ge_one le_rfl)

def exchange (f : ℝ → ℝ) (z : Patch 1 1) : Patch 1 1 :=
  (unit z.2,f ‖z.2‖ • z.1.val)

def stretch := exchange r

lemma stretch_norm (z : Patch 1 1) : ‖(stretch z).2‖ = radius z.2 := by
  change ‖radius z.2 • z.1.val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (positive _),norm_eq_of_mem_sphere z.1,mul_one]

lemma stretch_far {z : Patch 1 1} (h : 1 ≤ ‖z.2‖) : stretch z = SurgerySpace.flip z :=
  Prod.ext rfl (congrArg (fun t => t • z.1.val) (ge_one h))

lemma exchange_smooth {z : Patch 1 1} {f : ℝ → ℝ} (hz : z.2 ≠ 0)
    (hf : ContDiffAt ℝ ∞ f ‖z.2‖) :
    ContMDiffAt (Model 1 1) (Model 1 1) ∞ (exchange f) z := by
  have : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : ContDiffAt ℝ ∞ norm z.2 := contDiffAt_norm ℝ hz
  have hs : ContMDiffAt (Model 1 1) (𝓡 2) ∞ Prod.snd z := contMDiff_snd z
  have ha : ContMDiffAt (Model 1 1) (𝓡 2) ∞ (fun z => z.1.val) z :=
    ((contMDiff_coe_sphere (E := E 2) (n := 1)).comp contMDiff_fst) z
  exact ((unit_smooth hz).comp z hs).prodMk (((hf.comp _ ht).contMDiffAt.comp z hs).smul ha)

lemma exchange_cancel {z : Patch 1 1} {f g : ℝ → ℝ} (hz : z.2 ≠ 0)
    (hp : 0 < f ‖z.2‖) (he : g (f ‖z.2‖) = ‖z.2‖) :
    exchange g (exchange f z) = z := by
  apply Prod.ext
  · exact unit_smul _ hp
  change g ‖f ‖z.2‖ • z.1.val‖ • (unit z.2).val = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_eq_of_mem_sphere z.1,mul_one,
    he,unit_val hz,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

theorem stretch_local {z : Patch 1 1} (hz : z.2 ≠ 0) :
    IsLocalDiffeomorphAt (Model 1 1) (Model 1 1) ∞ stretch z := by
  have ht := norm_pos_iff.mpr hz
  have h := r_local ht
  have d := Change.of_local h
  have he : ‖(stretch z).2‖ = r ‖z.2‖ := stretch_norm z
  have hp := (positive z.2).trans_eq (stretch_norm z).symm
  have hq := norm_pos_iff.mp hp
  have hn : Tendsto (fun u : Patch 1 1 => ‖u.2‖) (𝓝 (stretch z)) (𝓝 (r ‖z.2‖)) := by
    rw [← he];exact continuous_snd.norm.continuousAt
  refine Curve.local_of_change (v := exchange h.localInverse) (y := stretch z) ⟨rfl,?_,?_,?_,?_⟩
  · filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hz)] with u hu
    exact exchange_smooth hu smooth.contDiffAt
  · filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hq),
      hn.eventually d.backward] with u hu hh
    exact exchange_smooth hu (contMDiffAt_iff_contDiffAt.mp hh)
  · filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hz),
      continuous_snd.norm.continuousAt.eventually d.left] with u hu hh
    exact exchange_cancel hu (positive _) hh
  · filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hq),
      hn.eventually d.right,(d.symm.tends.comp hn).eventually (lt_mem_nhds ht)] with u hu hh hh'
    exact exchange_cancel hu hh' hh


theorem stretch_inj {z v : Patch 1 1} (hz : z.2 ≠ 0) (hv : v.2 ≠ 0)
    (he : stretch z = stretch v) : z = v := by
  have h := (stretch_norm z).symm.trans ((congrArg (fun y : Patch 1 1 => ‖y.2‖) he).trans
    (stretch_norm v))
  have hn : ‖z.2‖ = ‖v.2‖ :=
    mono.injOn (norm_nonneg _) (norm_nonneg _) h
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hb' : radius z.2 • z.1.val = radius v.2 • v.1.val := hb
  rw [h] at hb'
  apply Prod.ext (Subtype.ext (smul_right_injective _ (positive v.2).ne' hb'))
  have hu : (unit z.2).val = (unit v.2).val := congrArg Subtype.val ha
  rw [unit_val hz,unit_val hv,hn] at hu
  exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hu

lemma stretch_polar (a k : Sphere 1) {t : ℝ} (ht : 0 < t) :
    stretch (k,t • a.val) = (a,r t • k.val) := by
  unfold stretch exchange
  rw [unit_smul _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht,norm_eq_of_mem_sphere a,mul_one]

theorem stretch_full {y : Patch 1 1} (hy : 1/2 < ‖y.2‖) :
    ∃ z : Patch 1 1, z.2 ≠ 0 ∧ stretch z = y := by
  obtain ⟨t,ht,he⟩ := r_range hy
  have hn : y.2 ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨(unit y.2,t • y.1.val),?_,?_⟩
  · exact smul_ne_zero ht.ne' (norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere y.1).trans_ne one_ne_zero))
  rw [stretch_polar _ _ ht,he,unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

end TwoLink.External.FibreBody.Height.Round
