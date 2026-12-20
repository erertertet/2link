module

public import TwoLink.External.CurveExtend

/-!
# An embedded arc with two normal ends

A path between the two sides suffices. Use a diffeomorphism supported
in the open set to pull a short normal arc toward the target end, then
apply the height construction. The new endpoint may be required to lie
in any prescribed neighborhood of the target parameter.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Filter Topology Function Metric Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X] {T U : Tube X}
  {a b : Sphere 1} {A : Set (Sphere 1)} {V : Set X} {s : ℝ}

lemma choose_box {p : X} (hp : p ≠ U.core b) (hA : A ∈ 𝓝 b)
    (hn : ∀ᶠ z in 𝓝 (U.core b), U.scalar z < 0 → z ∈ V) (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ball b d ⊆ A ∧ ∃ r : ℝ, 0 < r ∧ r < d^2 ∧ r < s ∧
      p ∉ U.box b d r ∧ MapsTo U.map (ball b d ×ˢ Ioo (-r) 0) V := by
  have h : ∀ᶠ z in 𝓝 (b,(0:ℝ)), U.map z ≠ p ∧ (U.scalar (U.map z) < 0 → U.map z ∈ V) :=
    U.emb.continuous.continuousAt.eventually
      ((isOpen_compl_singleton.eventually_mem (show U.core b ∈ {p}ᶜ from hp.symm)).and hn)
  obtain ⟨B,hB,W,hW,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨d,hd,hd'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hB hA)
  obtain ⟨l,u,⟨hl,hu⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min (sq_pos_of_pos hd) hs) (neg_pos.mpr hl))
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hr'
  have hne : l < -r := by linarith
  have hprod : closedBall b d ×ˢ Icc (-r) 0 ⊆ B ×ˢ W :=
    Set.prod_mono (hd'.trans inter_subset_left) ((Icc_subset_Ioo hne hu).trans hw)
  refine ⟨d,hd,ball_subset_closedBall.trans (hd'.trans inter_subset_right),r,hr,h₁,h₂,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    exact (hsub (hprod hz)).1 he
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    apply (hsub (hprod (show (x,t) ∈ closedBall b d ×ˢ Icc (-r) 0 from
      ⟨ball_subset_closedBall hx,Ioo_subset_Icc_self ht⟩))).2
    rw [scalar_map]
    exact ht.2

variable [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

theorem join (hT : T.Smooth) (hU : U.Smooth) (hV : IsOpen V) (ha : T.core a ∉ V)
    (hu : V ⊆ U.traceᶜ) (hne : T.core a ≠ U.core b) (hA : A ∈ 𝓝 b)
    (hn : ∀ᶠ z in 𝓝 (U.core b), U.scalar z < 0 → z ∈ V)
    (hs : 0 < s) (hj : ∀ u ∈ Ioc 0 s, ∀ v ∈ Ioc 0 s,
      JoinedIn V (T.map (a,u)) (U.map (b,-v))) :
    ∃ b' ∈ A, ∃ L : ℝ, 0 < L ∧ ∃ η : ℝ → X,
      InjOn η (Icc 0 L) ∧ (∀ t, RegularAt η t) ∧ MapsTo η (Ioo 0 L) V ∧
      (∀ᶠ t in 𝓝 0, η t = T.map (a,t)) ∧ ∀ᶠ t in 𝓝 L, η t = U.map (b',t-L) := by
  obtain ⟨d,hd,hda,r,hr,hr',hrs,h₀,hb⟩ := choose_box hne hA hn hs
  have hpos : r/4 ∈ Ioc 0 s := ⟨by linarith,by linarith⟩
  have h := hj s (right_mem_Ioc.mpr hs) _ hpos
  obtain ⟨D,hD,hfix⟩ := moves_of_joined hV h.source_mem h
  let γ := D ∘ (fun t => T.map (a,t))
  have hγ (t) : RegularAt γ t := (hT.fibre a t).move D
  have hi : Injective γ := D.injective.comp fun _ _ e => congrArg Prod.snd (T.emb.injective e)
  have hγ₀ : γ 0 ∉ U.box b d r := by
    change D (T.core a) ∉ _
    rw [(hfix _ ha).eq_of_nhds]
    exact h₀
  have hγ₁ : γ s = U.map (b,-r/4) := by
    rw [neg_div]
    exact hD
  have hm : MapsTo γ (Ioc 0 s) V := by
    intro t ht
    by_contra he
    have e : γ t = T.map (a,t) := D.injective (hfix _ he).eq_of_nhds
    exact he (e.symm ▸ (hj _ ht _ hpos).source_mem)
  obtain ⟨b',hb',L,hL,η,hη,hη',hηV,he,hl⟩ :=
    extend hU hd hr hr' hs hγ hi hγ₀ hγ₁ hu hm hb
  refine ⟨b',hda hb',L,hL,η,hη,hη',hηV,?_,hl⟩
  have hc : Continuous (fun t => T.map (a,t)) :=
    T.emb.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [he,hc.continuousAt.eventually (hfix _ ha)] with t ht h
  exact ht.trans h


attribute [local instance] local_circle

/-- Opposite sides of distinct arcs can be joined by an embedded
smooth arc, linear in the normal coordinate near both ends. -/
theorem arc (hU : U.Smooth) (hc : T.Crosses U) (hn : 1 < (T.trace ∩ U.trace).ncard)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    ∃ a ∈ U.gaps T, ∃ b ∈ U.gaps T, ¬ JoinedIn (U.gaps T) a b ∧
      ∃ L : ℝ, 0 < L ∧ ∃ γ : ℝ → X, InjOn γ (Icc 0 L) ∧
        (∀ t ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t ∧
          Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) γ t)) ∧
        MapsTo γ (Ioo 0 L) (T.traceᶜ ∩ U.traceᶜ) ∧
        (∀ᶠ t in 𝓝 0, γ t = U.map (a,t)) ∧ ∀ᶠ t in 𝓝 L, γ t = U.map (b,t-L) := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E 2) X
  obtain ⟨a,ha,b,hb,hne,s,hs,hj⟩ := path hc hn ht hu
  have ho : IsOpen (U.gaps T) := T.open_compl.preimage U.core_continuous
  have h : U.core a ≠ U.core b := fun e =>
    hne ((U.core_injective e) ▸ JoinedIn.refl ha)
  have hv : ∀ᶠ z in 𝓝 (U.core b), U.scalar z < 0 → z ∈ T.traceᶜ ∩ U.traceᶜ := by
    filter_upwards [T.open_compl.mem_nhds hb] with z hz h
    exact ⟨hz,fun he => h.ne (U.scalar_core he)⟩
  obtain ⟨b',hb',L,hL,γ,hi,hr,hm,h₀,h₁⟩ :=
    join hU hU (T.open_compl.inter U.open_compl) (fun h => h.2 (U.core_mem a))
      inter_subset_right h (pathComponentIn_mem_nhds (ho.mem_nhds hb)) hv hs hj
  exact ⟨a,ha,b',pathComponentIn_subset hb',fun h => hne (h.trans (JoinedIn.symm hb')),
    L,hL,γ,hi,fun t _ => hr t,hm,h₀,h₁⟩

end TwoLink.External.Curve.Tube
