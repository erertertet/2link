module

public import TwoLink.External.MeridianExtend

/-!
# The regular collar in normal coordinates

Near the outer sphere the disc coordinate is the second projection of
the inverse tube chart following radial projection. Varying just the
normal vector at fixed radius gives a smooth local right inverse.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Filter Topology Manifold SurgerySpace RelativeSmooth
open scoped ContDiff Manifold Topology

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}
  {D : Classifier T x} {F : D.Boundary}

structure Smooth (T : ProductTube L) : Prop where
  embedding : ∀ i, IsSmoothEmbedding (Model 2 1) (𝓡 4) ∞ (T.tubeMap i)
  inverse : ∀ i, ContMDiffOn (𝓡 4) (Model 2 1) ∞
    (fun y => ((T.chart.symm y).1.2,(T.chart.symm y).2)) (range (T.tubeMap i))

lemma Smooth.section_map (h : Smooth T) (i : Fin m) (p : Sphere 2) (r : ℝ) :
    ContDiff ℝ ∞ (fun v : E 2 => r • (T.tubeMap i (p,v)).val) := by
  have : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have h₀ : ContMDiff (𝓡 2) (Model 2 1) ∞ (fun v : E 2 => (p,v)) :=
    contMDiff_const.prodMk contMDiff_id
  have h₁ := (h.embedding i).contMDiff.comp h₀
  have h₂ : ContMDiff (𝓡 2) (𝓡 5) ∞ (fun v : E 2 => (T.tubeMap i (p,v)).val) :=
    (contMDiff_coe_sphere (E := E (4+1)) (n := 4)).comp h₁
  exact (contDiff_const (c := r)).smul (contMDiff_iff_contDiff.mp h₂)

namespace Classifier.Boundary.Extension

variable (G : F.Extension)

lemma coord_in_tube (i : Fin m) {z : E 5} (hz : z ∈ G.domain i) (hr : 1/2 ≤ ‖z‖) :
    ∃ p, unit z = T.tubeMap i (p,G.coord i z) :=
  (G.collar_iff i hr (G.coord_small i z)).mp ⟨hz,rfl⟩

lemma collar_smooth (h : Smooth T) (i : Fin m) {z : E 5}
    (hz : z ∈ G.domain i) (hr : 1/2 < ‖z‖) : ContDiffAt ℝ ∞ (G.coord i) z := by
  obtain ⟨p,hp⟩ := G.coord_in_tube i hz hr.le
  have hm : unit z ∈ range (T.tubeMap i) := ⟨_,hp.symm⟩
  have hi := (h.inverse i).contMDiffAt ((T.tubeOpen i).isOpen_range.mem_nhds hm)
  have hs := hi.comp z (unit_smooth (norm_pos_iff.mp (by linarith : 0 < ‖z‖)))
  have hs' : ContDiffAt ℝ ∞ (fun y : E 5 => (T.chart.symm (unit y)).2) z :=
    contMDiffAt_iff_contDiffAt.mp hs.snd
  apply hs'.congr_of_eventuallyEq
  filter_upwards [(G.open_domain i).mem_nhds hz,
    (isOpen_lt continuous_const continuous_norm).mem_nhds hr] with y hy hy'
  obtain ⟨q,hq⟩ := G.coord_in_tube i hy (le_of_lt hy')
  rw [hq]
  exact (congrArg Prod.snd (T.chart.left_inv
    (show ((i,q),G.coord i y) ∈ T.chart.source by rw [T.source];trivial))).symm

lemma collar_submersion (h : Smooth T) (i : Fin m) {z : E 5}
    (hz : z ∈ G.domain i) (hr : 1/2 < ‖z‖) : Function.Surjective (fderiv ℝ (G.coord i) z) := by
  obtain ⟨p,hp⟩ := G.coord_in_tube i hz hr.le
  let u (v : E 2) := ‖z‖ • (T.tubeMap i (p,v)).val
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : u (G.coord i z) = z := by
    unfold u
    rw [← hp,unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  have hl : G.coord i ∘ u =ᶠ[𝓝 (G.coord i z)] id := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (G.coord_small i z)]
      with v hv
    exact (G.coords_on_ray i p hv hr.le).2
  have hf : DifferentiableAt ℝ (G.coord i) (u (G.coord i z)) :=
    he.symm ▸ (G.collar_smooth h i hz hr).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ u (G.coord i z) :=
    (h.section_map i p ‖z‖).differentiable (by simp) _
  have hd := hl.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf hu,he,fderiv_id] at hd
  intro w
  exact ⟨fderiv ℝ u (G.coord i z) w,DFunLike.congr_fun hd w⟩

theorem regularize (h : Smooth T) (i : Fin m) :
    ∃ g : E 5 → E 2, BallRegular (G.domain i) (G.coord i) g (3/4) (1/2) (1/12) := by
  apply regularize_ball (G.open_domain i) (G.coord_cont i) (a := 1/2) (by norm_num)
    (by norm_num) (by norm_num) (G.compact_band i (by norm_num)) _ _ (by norm_num)
  · exact fun z hz => (G.collar_smooth h i hz.1 hz.2.1).contDiffWithinAt
  exact fun z hz _ => G.collar_submersion h i hz.1 hz.2.1

end Classifier.Boundary.Extension
end TwoLink.External.Meridian
