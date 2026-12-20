module

public import TwoLink.External.RegularTube
public import TwoLink.External.MeridianTrace

/-!
# Exact product tubes for the compact meridian levels

On the outer collar the tube is radial extension of the specified
link tube. On the remaining compact part it is a uniform smooth
product tube, still projecting exactly to the prescribed disk
coordinates.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped ContDiff Manifold Topology
open Function Set Filter Metric Manifold SurgerySpace

variable {m : ℕ} {L : TwoLink m} (M : Trace L) (i : Fin m)

def angle (x : E 5) := (M.T.chart.symm (unit x)).1.2

def recipe (q : E 5 × E 2) : E 5 :=
  ‖q.1‖ • (M.T.tubeMap i (M.angle q.1,q.2)).val

lemma angle_eq {x : E 5} {p : Sphere 2} {v : E 2}
    (he : unit x = M.T.tubeMap i (p,v)) : M.angle x = p := by
  unfold angle
  rw [he]
  exact congrArg (fun q => q.1.2) (M.T.chart.left_inv
    (show ((i,p),v) ∈ M.T.chart.source by rw [M.T.source]; trivial))

lemma center_direction {x : E 5} (hx : x ∈ (M.P i).locus) (hr : 3/4 < ‖x‖) :
    unit x = M.T.tubeMap i (M.angle x,0) := by
  obtain ⟨p,hp⟩ := (M.collar i x hr 0 (by simp)).mp hx
  rw [M.angle_eq i hp]
  exact hp

lemma recipe_zero {x : E 5} (hx : x ∈ (M.P i).locus) (hr : 3/4 < ‖x‖) :
    M.recipe i (x,0) = x := by
  change ‖x‖ • (M.T.tubeMap i (M.angle x,0)).val = _
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [← M.center_direction i hx hr,unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

lemma recipe_norm (q : E 5 × E 2) : ‖M.recipe i q‖ = ‖q.1‖ := by
  rw [recipe,norm_smul,norm_norm,norm_eq_of_mem_sphere,mul_one]

lemma recipe_proj {q : E 5 × E 2} (hr : 3/4 < ‖q.1‖) (hv : ‖q.2‖ < 1) :
    M.recipe i q ∈ (M.P i).U ∧ (M.P i).g (M.recipe i q) = q.2 := by
  apply (M.collar i _ (by rwa [M.recipe_norm]) _ hv).mpr
  exact ⟨M.angle q.1,unit_smul _ (by linarith : 0 < ‖q.1‖)⟩

lemma recipe_smooth {q : E 5 × E 2} (hr : 3/4 < ‖q.1‖)
    (ht : unit q.1 ∈ range (M.T.tubeMap i)) : ContDiffAt ℝ ∞ (M.recipe i) q := by
  have hn : q.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hi := (M.smooth.inverse i).contMDiffAt ((M.T.tubeOpen i).isOpen_range.mem_nhds ht)
  have ha : ContMDiffAt (𝓡 5) (𝓡 2) ∞ M.angle q.1 :=
    (hi.comp _ (unit_smooth hn)).fst
  have hb : ContMDiffAt 𝓘(ℝ,E 5 × E 2) (Model 2 1) ∞
      (fun z : E 5 × E 2 => (M.angle z.1,z.2)) q :=
    (ha.comp q contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
  have : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have hc := ((M.smooth.embedding i).contMDiff _).comp q hb
  have hd := (contMDiff_coe_sphere (E := E (4+1)) (n := 4) _).comp q hc
  exact ((contDiffAt_norm ℝ hn).comp q contDiffAt_fst).smul
    (contMDiffAt_iff_contDiffAt.mp hd)

lemma prescribed {x : E 5} (hx : x ∈ (M.P i).locus) (hr : 3/4 < ‖x‖) :
    x ∈ (M.P i).prescribed (M.recipe i) := by
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs : ∀ᶠ y in 𝓝 x, 3/4 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).eventually_mem hr
  have ht : Tendsto (Prod.fst : E 5 × E 2 → E 5) (𝓝 (x,0)) (𝓝 x) := continuous_fst.continuousAt
  have hv : ∀ᶠ q in 𝓝 (x,(0 : E 2)), ‖q.2‖ < 1 :=
    (isOpen_lt continuous_snd.norm continuous_const).eventually_mem (by simp)
  have hm : unit x ∈ range (M.T.tubeMap i) := ⟨_,(M.center_direction i hx hr).symm⟩
  have hu := (unit_smooth hn).continuousAt.eventually ((M.T.tubeOpen i).isOpen_range.eventually_mem hm)
  exact ⟨(ht.eventually hs).mp ((ht.eventually hu).mono fun _ h h' => M.recipe_smooth i h' h),
    ((ht.eventually hs).and hv).mono (fun _ h _ => (M.recipe_proj i h.1 h.2).2),
    hs.mono (fun _ h hy => M.recipe_zero i hy h)⟩

abbrev region := (M.P i).locus ∩ closedBall (0 : E 5) 1

structure FramedTube extends RegularLevel.Tube (M.P i) (M.region i) where
  close : ∀ q ∈ toTube.source, ‖map q - q.1.val‖ < 1/20
  radial : ∀ q ∈ toTube.source, 4/5 ≤ ‖q.1.val‖ → map q = M.recipe i (q.1.val,q.2)

theorem framed_tube : Nonempty (M.FramedTube i) := by
  obtain ⟨T,h⟩ := (M.P i).relative_tube (M.compact i) inter_subset_left
    (isClosed_le continuous_const continuous_norm) (C := M.recipe i)
    (J := {x | 4/5 ≤ ‖x‖}) (fun _ hx => M.prescribed i hx.1.1
      ((by norm_num : (3:ℝ)/4 < 4/5).trans_le hx.2)) (by norm_num : (0:ℝ) < 1/20)
  exact ⟨⟨T,fun q hq => (h q hq).1,fun q hq => (h q hq).2⟩⟩

namespace FramedTube

variable {M i} (T : M.FramedTube i) {q : (M.P i).Space × E 2}

abbrev source := T.toTube.source

lemma norm_radial (hq : q ∈ T.source) (hr : 4/5 ≤ ‖q.1.val‖) :
    ‖T.map q‖ = ‖q.1.val‖ := by
  rw [T.radial q hq hr,M.recipe_norm]

lemma small_image (hq : q ∈ T.source) (hr : ‖q.1.val‖ < 4/5) : ‖T.map q‖ < 9/10 := by
  linarith [norm_le_norm_sub_add (T.map q) q.1.val,T.close q hq]

lemma norm_le_iff (hq : q ∈ T.source) {t : ℝ} (ht : 9/10 ≤ t) :
    ‖T.map q‖ ≤ t ↔ ‖q.1.val‖ ≤ t := by
  rcases lt_or_ge ‖q.1.val‖ (4/5) with h | h
  · exact iff_of_true ((T.small_image hq h).le.trans ht) (by linarith)
  rw [T.norm_radial hq h]

lemma norm_lt_iff (hq : q ∈ T.source) {t : ℝ} (ht : 9/10 ≤ t) :
    ‖T.map q‖ < t ↔ ‖q.1.val‖ < t := by
  rcases lt_or_ge ‖q.1.val‖ (4/5) with h | h
  · exact iff_of_true ((T.small_image hq h).trans_le ht) (by linarith)
  rw [T.norm_radial hq h]

lemma ray_formula (hq : q ∈ T.source) (hr : 4/5 ≤ ‖q.1.val‖) {p : Sphere 2}
    (hp : unit q.1.val = L.component i p) :
    T.map q = ‖q.1.val‖ • (M.T.tubeMap i (p,q.2)).val := by
  have he : unit q.1.val = M.T.tubeMap i (p,0) := hp.trans (M.T.zero i p).symm
  rw [T.radial q hq hr]
  change ‖q.1.val‖ • (M.T.tubeMap i (M.angle q.1.val,q.2)).val = _
  rw [M.angle_eq i he]

lemma on_ray {x : (M.P i).Space} {p : Sphere 2} {r : ℝ}
    (hr : 4/5 ≤ r) (hr' : r ≤ 1) (hx : x.val = r • (L.component i p).val)
    {v : E 2} (hv : ‖v‖ < T.radius) :
    (x,v) ∈ T.source ∧ T.map (x,v) = r • (M.T.tubeMap i (p,v)).val := by
  have hr0 : 0 < r := by linarith
  have hn : ‖x.val‖ = r := by
    rw [hx,norm_smul,Real.norm_of_nonneg hr0.le,norm_eq_of_mem_sphere,mul_one]
  have hb : x ∈ T.base :=
    T.covers _ ⟨x.property,mem_closedBall.mpr (by rw [dist_zero_right,hn];exact hr')⟩
  have hs : (x,v) ∈ T.source := ⟨hb,mem_ball_zero_iff.mpr hv⟩
  have hu : unit x.val = L.component i p := by rw [hx,unit_smul _ hr0]
  have h := T.ray_formula hs (show 4/5 ≤ ‖x.val‖ by rwa [hn]) hu
  exact ⟨hs,h.trans (by rw [show (x,v).1 = x from rfl,hn])⟩

end FramedTube

end TwoLink.External.Meridian.Trace
