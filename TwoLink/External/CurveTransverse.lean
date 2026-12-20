module

public import TwoLink.External.CurvePush
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Transverse crossings

The pair of normal coordinates is a local homeomorphism at each
transverse intersection. The differential criterion is invariant under
smooth changes of the ambient surface.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  [TopologicalSpace Y] [ChartedSpace (E 2) Y] {T U : Tube X} {p : X}

lemma pair_smooth (hT : T.Smooth) (hU : U.Smooth) (hp : p ∈ T.trace ∩ U.trace) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ × ℝ) ∞ (fun z => (T.scalar z,U.scalar z)) p :=
  (hT.scalar (T.trace_subset hp.1)).prodMk_space (hU.scalar (U.trace_subset hp.2))

theorem TransverseAt.crossingAt [IsManifold (𝓡 2) ∞ X] (h : T.TransverseAt U p)
    (hT : T.Smooth) (hU : U.Smooth) (hp : p ∈ T.trace ∩ U.trace) : T.CrossingAt U p := by
  let F := fun z => (T.scalar z,U.scalar z)
  let e := chartAt (E 2) p
  let g := F ∘ e.symm
  have hs : p ∈ e.source := mem_chart_source _ _
  have hc := pair_smooth hT hU hp
  have he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm (e p) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  have hg : ContDiffAt ℝ ∞ g (e p) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq he (e.left_inv hs))
  have hi : Bijective (fderiv ℝ g (e p)) := by
    unfold TransverseAt at h
    rw [mfderiv,ite_eq_left (hc.mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds
      (by simp)] at h
    exact h
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ g (e p))
    (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2)
  have hd : HasFDerivAt g (A : E 2 →L[ℝ] ℝ × ℝ) (e p) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  let ψ := hg.toOpenPartialHomeomorph g hd (by simp)
  have hψ : e p ∈ ψ.source := hg.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e.trans ψ,⟨hs,hψ⟩,?_⟩
  filter_upwards [e.open_source.mem_nhds hs] with z hz
  exact congrArg F (e.left_inv hz)

theorem Transverse.crosses [IsManifold (𝓡 2) ∞ X] (h : T.Transverse U)
    (hT : T.Smooth) (hU : U.Smooth) : T.Crosses U :=
  fun _ hp => (h _ hp).crossingAt hT hU hp

theorem TransverseAt.push (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ Y) (h : T.TransverseAt U p)
    (hT : T.Smooth) (hU : U.Smooth) (hp : p ∈ T.trace ∩ U.trace) :
    (T.push D).TransverseAt (U.push D) (D p) := by
  let F := fun z => (T.scalar z,U.scalar z)
  let G := fun z => ((T.push D).scalar z,(U.push D).scalar z)
  have hg : G =ᶠ[𝓝 (D p)] F ∘ D.symm := by
    have hd := D.symm.continuous.continuousAt (x := D p) |>.tendsto
    rw [D.symm_apply_apply] at hd
    filter_upwards [hd.eventually (T.emb.isOpen_range.mem_nhds (T.trace_subset hp.1)),
      hd.eventually (U.emb.isOpen_range.mem_nhds (U.trace_subset hp.2))] with y ht hu
    unfold G F
    rw [comp_apply,← T.push_scalar D ht,← U.push_scalar D hu,D.apply_symm_apply]
  have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ × ℝ) ∞ F (D.symm (D p)) := by
    rw [D.symm_apply_apply]
    exact pair_smooth hT hU hp
  have h' : Bijective (mfderiv (𝓡 2) 𝓘(ℝ,ℝ × ℝ) F (D.symm (D p))) := by
    rw [D.symm_apply_apply]
    exact h
  change Bijective (mfderiv (𝓡 2) 𝓘(ℝ,ℝ × ℝ) G (D p))
  rw [hg.mfderiv_eq,mfderiv_comp (D p) (hf.mdifferentiableAt (by simp))
    ((D.symm.contMDiff_toFun _).mdifferentiableAt (by simp))]
  exact (tangentSpaceCast _ _ _).bijective.comp
    (h'.comp ((D.symm.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective)

theorem Transverse.push (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ Y) (h : T.Transverse U)
    (hT : T.Smooth) (hU : U.Smooth) : (T.push D).Transverse (U.push D) := by
  intro y hy
  obtain ⟨x,rfl⟩ := D.surjective y
  change D x ∈ (T.push D).trace ∩ (U.push D).trace at hy
  rw [mem_inter_iff,mem_push_trace,mem_push_trace] at hy
  exact (h x hy).push D hT hU hy

end TwoLink.External.Curve.Tube
