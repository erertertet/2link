module

public import TwoLink.External.CurveCount

/-!
# Transversality depends only on the traces

A smooth parametrization lying in a tube core factors locally through
an angular coordinate. The nonzero scalar derivative test can thus
be applied with any tube having the same core image.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Curve.Tube

open scoped Topology Manifold ContDiff
open Function Filter Set Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T U V W : Tube X} {γ : ℝ → X} {t : ℝ}

lemma Smooth.angular (hU : U.Smooth) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t)
    (hu : ∀ᶠ s in 𝓝 t, γ s ∈ U.trace) :
    ∃ (a : Sphere 1) (k : ℝ → ℝ), DifferentiableAt ℝ k t ∧
      γ =ᶠ[𝓝 t] fun s => U.core (rotate (k s) a) := by
  let a := U.base (γ t)
  let h := rotate_local a 0
  let k := h.localInverse ∘ U.base ∘ γ
  have hc := (hU.base (U.trace_subset hu.self_of_nhds)).comp t hγ
  have he : rotate 0 a = (U.base ∘ γ) t := rotate_zero _
  have hv : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ h.localInverse ((U.base ∘ γ) t) := by
    rw [← he]
    exact h.contMDiffAt_localInverse
  have hh := hc.continuousAt.tendsto
  rw [← he] at hh
  refine ⟨a,k,(contMDiffAt_iff_contDiffAt.mp (hv.comp t hc)).differentiableAt (by simp),?_⟩
  filter_upwards [hu,hh.eventually h.localInverse_eventuallyEq_right] with s hs hs'
  rw [show rotate (k s) a = U.base (γ s) from hs']
  obtain ⟨z,hz⟩ := hs
  rw [← hz,core,base_map]
  rfl

lemma transverse_of_path (hT : T.Smooth) (hU : U.Smooth)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t)
    (ht : γ t ∈ T.trace) (hu : ∀ᶠ s in 𝓝 t, γ s ∈ U.trace)
    (hd : deriv (T.scalar ∘ γ) t ≠ 0) : T.TransverseAt U (γ t) := by
  obtain ⟨a,k,hk,he⟩ := hU.angular hγ hu
  rw [he.self_of_nhds] at ht ⊢
  rw [(he.fun_comp T.scalar).deriv_eq] at hd
  exact ((transverse_param hT hU hk ht).mp hd).1

lemma Transverse.replace_right (h : T.Transverse U) (hT : T.Smooth)
    (hU : U.Smooth) (hW : W.Smooth) (he : W.trace = U.trace) : T.Transverse W := by
  intro p hp
  rw [he] at hp
  obtain ⟨ht,a,rfl⟩ := hp
  let γ (s : ℝ) := U.core (rotate s a)
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ 0 :=
    (hU _).contMDiffAt.comp 0 ((rotate_local a 0).contMDiffAt.prodMk contMDiffAt_const)
  have h₀ : γ 0 = U.core a := congrArg U.core (rotate_zero a)
  rw [← h₀] at ht ⊢
  refine transverse_of_path hT hW hγ ht (Eventually.of_forall ?_) ?_
  · intro t; rw [he]; exact U.core_mem _
  exact (transverse_iff hT hU ht).mp (h _ ⟨ht,U.core_mem _⟩)

theorem Transverse.congr (h : T.Transverse U) (hT : T.Smooth) (hU : U.Smooth)
    (hV : V.Smooth) (hW : W.Smooth) (hv : V.trace = T.trace) (hw : W.trace = U.trace) :
    V.Transverse W :=
  (((h.replace_right hT hU hW hw).symm hT hW).replace_right hW hT hV hv).symm hW hV

end TwoLink.External.Curve.Tube
