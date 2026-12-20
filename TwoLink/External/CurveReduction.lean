module

public import TwoLink.External.CurveSplit

/-!
# Simultaneously reducing two possible intersection counts

For more than one crossing, the auxiliary arc joins distinct gaps.
One resulting circle closes the arc along the first interval of U.
A twist of U follows the arc in reverse and closes it along the other
interval. In the disjoint case the auxiliary arc itself crosses T
once, and both resulting circles then have one crossing.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] {T U : Tube X}

lemma layout_of_bridge (O : Orientation X) (hT : T.Smooth) (hU : U.Smooth) (hc : T.Transverse U)
    {b : Sphere 1} {W : Window} {L : ℝ} {γ : ℝ → X}
    (h : U.Bridge U (rotate W.d b) b U.traceᶜ L γ)
    (ha : rotate W.d b ∈ U.gaps T) (hb : b ∈ U.gaps T) (hm : U.round b W.m ∉ T.trace) :
    ∃ w R, Layout T U b W L w R γ := by
  obtain ⟨w,R,hr⟩ := h.ribbon O hU
  obtain ⟨v,hv⟩ := hr.collar h.pos h.inside
  exact ⟨v,R,hT,hU,hc,h,hv,hr.along,by rw [round,rotate_zero];exact hb,ha,hm⟩

attribute [local instance] local_circle

theorem reduce (O : Orientation X) (hT : T.Smooth) (hU : U.Smooth) (hc : T.Transverse U)
    (hn : 1 < (T.trace ∩ U.trace).ncard)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    ∃ (Z : Tube X) (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X), Z.Smooth ∧ U.Transverse Z ∧
      (U.trace ∩ Z.trace).ncard = 1 ∧ Z.Dehn D (-1) ∧ T.Transverse Z ∧
      (T.trace ∩ Z.trace).Finite ∧ (T.trace ∩ Z.trace).ncard < (T.trace ∩ U.trace).ncard ∧
      T.Transverse (U.push D) ∧ (T.trace ∩ (U.push D).trace).Finite ∧
      (T.trace ∩ (U.push D).trace).ncard < (T.trace ∩ U.trace).ncard := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E 2) X
  obtain ⟨a,ha,b,hb,hne,s,hs,hj⟩ := path (hc.crosses hT hU) hn ht hu
  have ho : IsOpen (U.gaps T) := T.open_compl.preimage U.core_continuous
  have h : U.core a ≠ U.core b := fun e =>
    hne ((U.core_injective e) ▸ JoinedIn.refl ha)
  have hv : ∀ᶠ z in 𝓝 (U.core b), U.scalar z < 0 → z ∈ T.traceᶜ ∩ U.traceᶜ := by
    filter_upwards [T.open_compl.mem_nhds hb] with z hz h
    exact ⟨hz,fun he => h.ne (U.scalar_core he)⟩
  obtain ⟨b',hb',L,hL,γ,hi,hr,hm,h₀,h₁⟩ :=
    join hU hU (T.open_compl.inter U.open_compl) (fun h => h.2 (U.core_mem a))
      inter_subset_right h (pathComponentIn_mem_nhds (ho.mem_nhds hb)) hv hs hj
  have hf := finite_of_ncard_ne_zero (show (T.trace ∩ U.trace).ncard ≠ 0 by omega)
  have hb'' : b' ∈ U.gaps T := pathComponentIn_subset hb'
  have hne' : ¬ JoinedIn (U.gaps T) a b' := fun h => hne (h.trans (JoinedIn.symm hb'))
  obtain ⟨W,rfl,hw⟩ := choose_window hf (show b' ≠ a from
    fun h => hne' (h ▸ JoinedIn.refl hb''))
  have hg : U.Bridge U (rotate W.d b') b' U.traceᶜ L γ :=
    ⟨hL,hi,hr,fun _ hx => (hm hx).2,h₀,h₁⟩
  obtain ⟨w,R,hA⟩ := layout_of_bridge O hT hU hc hg ha hb'' hw
  have hE : T.hits (Icc 0 L) γ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨⟨hl,hu⟩,hp⟩
    change γ t ∈ T.trace at hp
    rcases hl.eq_or_lt with h|h
    · exact ha (by rwa [← h,hg.start] at hp)
    rcases hu.eq_or_lt with h'|h'
    · exact hb'' (by rwa [h',hg.stop] at hp)
    exact (hm ⟨h,h'⟩).1 hp
  obtain ⟨hf₁,hf₂,_⟩ := split_count hf b' W
  obtain ⟨Z,D,hZ,htZ,hcZ,hD,hs,hs'⟩ := hA.realize hf₁ hf₂ (by rw [hE];exact finite_empty)
    (by unfold Simple;rw [hE];simp)
  obtain ⟨ha₁,ha₂⟩ := proper_parts hf ha hb'' hne'
  have hs₁ := hs.bound
  have hs₂ := hs'.bound
  rw [hE,ncard_empty,add_zero] at hs₁ hs₂
  exact ⟨Z,D,hZ,htZ,hcZ,hD,hs.transverse,hs.finite,hs₁.trans_lt ha₁,
    hs'.transverse,hs'.finite,hs₂.trans_lt ha₂⟩

theorem disjoint_bridge (h : Disjoint T.trace U.trace) (hT : T.Smooth) (hU : U.Smooth)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) (a : Sphere 1) :
    ∃ b L γ, b ≠ a ∧ U.Bridge U a b U.traceᶜ L γ ∧
      (T.hits (Icc 0 L) γ).ncard = 1 ∧ T.Simple (Icc 0 L) γ := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E 2) X
  have aux : ∃ b L γ, b ≠ a ∧ U.Bridge U a b U.traceᶜ L γ ∧ ∃ t ∈ Ioo 0 L, ∃ p : Sphere 1,
      (∀ u ∈ Icc 0 L, γ u ∈ T.trace ↔ u = t) ∧
      ((∀ᶠ u in 𝓝 t, γ u = T.map (p,u-t)) ∨ ∀ᶠ u in 𝓝 t, γ u = T.map (p,-(u-t))) := by
    rcases aligned_or_flip h ht hu with hp|hp
    · obtain ⟨c,L,γ,hc,hγ,t,h₁,b,he,hb⟩ := aligned_bridge h hT hU hp a
      exact ⟨c,L,γ,hc,hγ,t,h₁,b,he,Or.inl hb⟩
    · obtain ⟨c,L,γ,hc,hγ,t,h₁,b,he,hb⟩ :=
        aligned_bridge (by rwa [flip_trace]) hT.flip hU hp a
      rw [flip_trace] at he
      exact ⟨c,L,γ,hc,hγ,t,h₁,b,he,Or.inr hb⟩
  obtain ⟨b,L,γ,hb,hγ,t,ht,p,he,hp⟩ := aux
  have hh : T.hits (Icc 0 L) γ = {t} := by
    ext u
    exact ⟨fun hu => (he _ hu.1).mp hu.2,fun hu => by
      obtain rfl := mem_singleton_iff.mp hu
      exact ⟨Ioo_subset_Icc_self ht,(he _ (Ioo_subset_Icc_self ht)).mpr rfl⟩⟩
  refine ⟨b,L,γ,hb,hγ,ncard_eq_one.mpr ⟨t,hh⟩,?_⟩
  unfold Simple
  rw [hh]
  intro u hu
  obtain rfl := mem_singleton_iff.mp hu
  rcases hp with hp|hp
  · have he' : T.scalar ∘ γ =ᶠ[𝓝 u] (fun s => s-u) := by
      filter_upwards [hp] with s hs;rw [comp_apply,hs,scalar_map]
    rw [he'.deriv_eq]
    simp
  · have he' : T.scalar ∘ γ =ᶠ[𝓝 u] (fun s => -(s-u)) := by
      filter_upwards [hp] with s hs;rw [comp_apply,hs,scalar_map]
    rw [he'.deriv_eq]
    simp


theorem reduce_disjoint (O : Orientation X) (hT : T.Smooth) (hU : U.Smooth)
    (h : Disjoint T.trace U.trace)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    ∃ (Z : Tube X) (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X), Z.Smooth ∧ U.Transverse Z ∧
      (U.trace ∩ Z.trace).ncard = 1 ∧ Z.Dehn D (-1) ∧ T.Transverse Z ∧
      (T.trace ∩ Z.trace).Finite ∧ (T.trace ∩ Z.trace).ncard = 1 ∧
      T.Transverse (U.push D) ∧ (T.trace ∩ (U.push D).trace).Finite ∧
      (T.trace ∩ (U.push D).trace).ncard = 1 := by
  obtain ⟨b,L,γ,hb,hγ,hk,hs⟩ := disjoint_bridge h hT hU ht hu (Spin.vector 1)
  have hf : (T.trace ∩ U.trace).Finite := by rw [disjoint_iff_inter_eq_empty.mp h];exact finite_empty
  obtain ⟨W,he,hw⟩ := choose_window hf hb
  rw [← he] at hγ
  have ha (x : Sphere 1) : x ∈ U.gaps T := disjoint_right.mp h (U.core_mem x)
  have hc : T.Transverse U := fun _ hp => False.elim (disjoint_left.mp h hp.1 hp.2)
  obtain ⟨w,R,hA⟩ := layout_of_bridge O hT hU hc hγ (ha _) (ha _) hw
  obtain ⟨hf₁,hf₂,hm⟩ := split_count hf b W
  rw [disjoint_iff_inter_eq_empty.mp h,ncard_empty] at hm
  obtain ⟨Z,D,hZ,htZ,hcZ,hD,hi,hj⟩ := hA.realize hf₁ hf₂
    (finite_of_ncard_ne_zero (by omega)) hs
  have h₁ := hi.bound
  have h₂ := hj.bound
  have h₃ := hi.occurs (by omega)
  have h₄ := hj.occurs (by omega)
  exact ⟨Z,D,hZ,htZ,hcZ,hD,hi.transverse,hi.finite,by omega,
    hj.transverse,hj.finite,by omega⟩

end TwoLink.External.Curve.Tube
