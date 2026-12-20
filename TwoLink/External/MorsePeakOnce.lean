module

public import TwoLink.External.MorsePeakSard

/-!
# Nonseparation across a single transverse crossing

A two-sided curve meeting another once cannot separate their surface.
Indeed, the punctured second circle connects points on opposite
sides of the first. A locally constant function on the complement
therefore has identical side values at the crossing, hence everywhere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Curve.Tube

open scoped Topology ContDiff Manifold
open Function Filter Set Manifold

variable {X α : Type} [TopologicalSpace X] {T U : Tube X} {p : X}

lemma compl_dense (T : Tube X) : Dense T.traceᶜ := by
  intro x
  by_cases hx : x ∈ T.trace
  · apply mem_closure_iff.mpr
    intro W ho hw
    obtain ⟨z,hz,h⟩ := T.near hx true (ho.eventually_mem hw)
    exact ⟨z,hz,fun h' => half_ne h (T.scalar_core h')⟩
  exact subset_closure hx

lemma punctured (h : T.trace ∩ U.trace = {p}) (hp : p ∈ T.trace) :
    IsPreconnected (T.trace ∩ U.traceᶜ) := by
  obtain ⟨a,rfl⟩ := hp
  have he : T.trace ∩ U.traceᶜ = T.core '' {a}ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨v,rfl⟩,hv⟩
      refine ⟨v,fun he' => ?_,rfl⟩
      have hp : T.core a ∈ T.trace ∩ U.trace := by rw [h];rfl
      exact hv ((show v = a from he').symm ▸ hp.2)
    rintro ⟨v,hv,rfl⟩
    refine ⟨T.core_mem _,fun hu => hv (T.core_injective ?_)⟩
    exact (show T.core v ∈ T.trace ∩ U.trace from ⟨T.core_mem _,hu⟩) |>
      fun h' => mem_singleton_iff.mp (h ▸ h')
  rw [he]
  exact (sphereChart a).isPathConnected.isConnected.isPreconnected.image _ T.core_continuous.continuousOn

lemma CrossingAt.side_point (h : T.CrossingAt U p) (hp : p ∈ T.trace ∩ U.trace)
    {f : X → α} (hf : LocalOn (univ ∩ U.traceᶜ) f) (s : Bool) :
    ∃ z ∈ T.trace ∩ U.traceᶜ, f z = U.side f s p := by
  obtain ⟨e,hs,he⟩ := h
  have ht := e.map_source hs
  have hz : e p = (0,0) := by
    rw [he.self_of_nhds,T.scalar_core hp.1,U.scalar_core hp.2]
  have hc := e.continuousAt_symm ht
  unfold ContinuousAt at hc
  rw [e.left_inv hs] at hc
  have hu := U.germ isOpen_univ hf s hp.2 (mem_univ _)
  have hg : ∀ᶠ w in 𝓝 ((0,0) : ℝ × ℝ), w ∈ e.target ∧ e.symm w ∈ range T.map ∧
      (T.scalar (e.symm w),U.scalar (e.symm w)) = w ∧
      (U.scalar (e.symm w) ∈ half s → f (e.symm w) = U.side f s p) := by
    rw [← hz]
    filter_upwards [e.open_target.mem_nhds ht,
      hc.eventually (T.emb.isOpen_range.mem_nhds (T.trace_subset hp.1)),hc.eventually he,
      hc.eventually hu] with w hw hT he' hg'
    exact ⟨hw,hT,he'.symm.trans (e.right_inv hw),hg'⟩
  obtain ⟨V,hV,W,hW,h'⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨t,ht',hts⟩ := half_near s hW
  obtain ⟨_,hx,h₁,h₂⟩ := h' (show ((0:ℝ),t) ∈ V ×ˢ W from ⟨mem_of_mem_nhds hV,ht'⟩)
  have h₃ : U.scalar (e.symm (0,t)) = t := congrArg Prod.snd h₁
  have h₄ : U.scalar (e.symm (0,t)) ∈ half s := h₃.symm ▸ hts
  exact ⟨e.symm (0,t),⟨(T.scalar_zero hx).mp (congrArg Prod.fst h₁),
    fun h => half_ne h₄ (U.scalar_core h)⟩,h₂ h₄⟩

lemma Crosses.nonseparating [T2Space X] (h : T.Crosses U) (he : T.trace ∩ U.trace = {p})
    (ht : IsPreconnected T.traceᶜ) : IsPreconnected U.traceᶜ := by
  have hp : p ∈ T.trace ∩ U.trace := by rw [he];rfl
  have hc : IsPreconnected (univ : Set X) := by
    rw [← T.compl_dense.closure_eq]
    exact ht.closure
  have hu : IsPreconnected (univ ∩ U.trace) := by rw [univ_inter];exact U.trace_connected
  have h₁ := punctured he hp.1
  intro A B ho ho' hs ha hb
  by_contra hn
  let f (x : X) := x ∈ A
  have hf : LocalOn (univ ∩ U.traceᶜ) f := by
    intro x hx
    rcases hs hx.2 with ha'|hb'
    · filter_upwards [ho.mem_nhds ha'] with y hy _ using propext (iff_of_true hy ha')
    filter_upwards [ho'.mem_nhds hb'] with y hy h
    exact propext (iff_of_false (fun h' => hn ⟨y,h.2,h',hy⟩) (fun h' => hn ⟨x,hx.2,h',hb'⟩))
  obtain ⟨z,hz,hz'⟩ := (h p hp).side_point hp hf true
  obtain ⟨w,hw,hw'⟩ := (h p hp).side_point hp hf false
  have hh : U.side f true p = U.side f false p :=
    hz'.symm.trans (((hf.mono (show T.trace ∩ U.traceᶜ ⊆ univ ∩ U.traceᶜ from fun _ h => ⟨mem_univ _,h.2⟩)).constant h₁ hz hw).trans hw')
  have hu' (x : X) (hx : x ∈ univ ∩ U.trace) : U.side f true x = U.side f false x :=
    ((U.side_local isOpen_univ hf true).constant hu hx ⟨mem_univ _,hp.2⟩).trans
      (hh.trans ((U.side_local isOpen_univ hf false).constant hu ⟨mem_univ _,hp.2⟩ hx))
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb,hb'⟩ := hb
  have eq := U.no_jump isOpen_univ hc hf hu' ⟨mem_univ _,ha⟩ ⟨mem_univ _,hb⟩
  exact hn ⟨b,hb,Eq.mp eq ha',hb'⟩

theorem Transverse.nonseparating [T2Space X] [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]
    (h : T.Transverse U) (hT : T.Smooth) (hU : U.Smooth)
    (hf : (T.trace ∩ U.trace).Finite) (h₁ : (T.trace ∩ U.trace).ncard = 1)
    (ht : IsPreconnected T.traceᶜ) : IsPreconnected U.traceᶜ := by
  obtain ⟨p,he⟩ := Finset.card_eq_one.mp (show hf.toFinset.card = 1 by rwa [← ncard_eq_toFinset_card _ hf])
  have he' : T.trace ∩ U.trace = {p} := by
    rw [← hf.coe_toFinset,he,Finset.coe_singleton]
  exact (h.crosses hT hU).nonseparating he' ht

end TwoLink.External.Curve.Tube
