module

public import TwoLink.External.CurveFacing

/-!
# Two disjoint bridges for disjoint circles

The second bridge starts at the terminal parameter of the first
and exits through its opposite side. Its interior avoids the entire
first bridge. At the other circle the two parameters are distinct.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]

structure Bridge (T U : Tube X) (a b : Sphere 1) (V : Set X) (L : ℝ) (γ : ℝ → X) : Prop where
  pos : 0 < L
  inj : InjOn γ (Icc 0 L)
  regular : ∀ t, RegularAt γ t
  inside : MapsTo γ (Ioo 0 L) V
  left : ∀ᶠ t in 𝓝 0, γ t = T.map (a,t)
  right : ∀ᶠ t in 𝓝 L, γ t = U.map (b,t-L)

variable {T U : Tube X} {a b : Sphere 1} {V : Set X} {L : ℝ} {γ : ℝ → X}

lemma Bridge.start (h : T.Bridge U a b V L γ) : γ 0 = T.core a := h.left.self_of_nhds

lemma Bridge.stop (h : T.Bridge U a b V L γ) : γ L = U.core b := by
  rw [h.right.self_of_nhds,sub_self]
  rfl

lemma Bridge.continuous (h : T.Bridge U a b V L γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (h.regular t).1.continuousAt

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

theorem first_bridge (h : Disjoint T.trace U.trace) (hT : T.Smooth) (hU : U.Smooth)
    (hp : T.Aligned U) (a : Sphere 1) :
    ∃ b L γ, U.Bridge T a b (T.traceᶜ ∩ U.traceᶜ) L γ := by
  have hne : U.core a ≠ T.core a := fun he => disjoint_right.mp h (U.core_mem a)
    (he.symm ▸ T.core_mem a)
  have hn : ∀ᶠ z in 𝓝 (T.core a), T.scalar z < 0 → z ∈ T.traceᶜ ∩ U.traceᶜ := by
    filter_upwards [U.open_compl.mem_nhds (disjoint_left.mp h (T.core_mem a))] with z hz he
    exact ⟨fun h' => he.ne (T.scalar_core h'),hz⟩
  obtain ⟨r,hr,hj⟩ := (hp a a).1
  obtain ⟨b,_,L,hL,γ,hi,hγ,hm,h₀,h₁⟩ := join hU hT (T.open_compl.inter U.open_compl)
    (fun e => e.2 (U.core_mem a)) inter_subset_left hne univ_mem hn hr hj
  exact ⟨b,L,γ,hL,hi,hγ,hm,h₀,h₁⟩

theorem second_bridge (h : Disjoint T.trace U.trace) (hT : T.Smooth) (hU : U.Smooth)
    (hp : T.Aligned U) (hg : U.Bridge T a b (T.traceᶜ ∩ U.traceᶜ) L γ) :
    ∃ c M η, c ≠ a ∧ T.Bridge U b c (Slit.off γ L (T.traceᶜ ∩ U.traceᶜ)) M η := by
  let V := T.traceᶜ ∩ U.traceᶜ
  let R := Slit.off γ L V
  have hop : IsOpen R :=
    (T.open_compl.inter U.open_compl).sdiff (isCompact_Icc.image hg.continuous).isClosed
  have ht : γ L ∈ T.trace := hg.stop.symm ▸ T.core_mem b
  have hu : γ L ∉ U.trace := disjoint_left.mp h ht
  have hm : ∀ t ∈ Ico 0 L, γ t ≠ T.core b :=
    fun t h' he => h'.2.ne (hg.inj (Ico_subset_Icc_self h')
      (right_mem_Icc.mpr hg.pos.le) (he.trans hg.stop.symm))
  have he := endpoint_gap hg.continuous hg.right hm
  have hr : ∀ᶠ z in 𝓝 (T.core b), 0 < T.scalar z → z ∈ R := by
    filter_upwards [he,U.open_compl.mem_nhds (disjoint_left.mp h (T.core_mem b))]
      with z hz hy hv
    exact ⟨⟨fun h' => hv.ne' (T.scalar_core h'),hy⟩,hz hv⟩
  have hneg : -a ≠ a := (ne_neg_of_mem_unit_sphere ℝ a).symm
  have h₀ : U.core (-a) ∉ γ '' Icc 0 L := by
    rintro ⟨t,ht',he⟩
    rcases ht'.1.eq_or_lt with e|e
    · rw [← e,hg.start] at he
      exact hneg (U.core_injective he).symm
    rcases ht'.2.lt_or_eq with e'|e'
    · exact (hg.inside (show t ∈ Ioo 0 L from ⟨e,e'⟩)).2 ⟨_,he.symm⟩
    · exact hu ⟨_,he.symm.trans (congrArg γ e')⟩
  have hs : ∀ᶠ z in 𝓝 (U.core (-a)), U.scalar z < 0 → z ∈ R := by
    filter_upwards [(isCompact_Icc.image hg.continuous).isClosed.isOpen_compl.mem_nhds h₀,
      T.open_compl.mem_nhds (disjoint_right.mp h (U.core_mem (-a)))] with z hz hx hv
    exact ⟨⟨hx,fun h' => hv.ne (U.scalar_core h')⟩,hz⟩
  have h' := ((hp (-a) b).2).shrink hr hs (fun _ hx _ hy =>
    Slit.bypass hg.regular hg.inj T.open_compl (subset_compl_iff_disjoint_left.mpr h)
      hg.pos hg.inside hu (fun hh => hh ht) hg.left hx hy)
  have hne : T.core b ≠ U.core (-a) :=
    fun e => disjoint_left.mp h (T.core_mem b) ⟨_,e.symm⟩
  obtain ⟨s,hsp,hj⟩ := h'
  obtain ⟨c,hc,M,hM,η,hi,hη,hm,h₁,h₂⟩ := join hT hU hop
    (fun e => e.1.1 (T.core_mem b)) (sdiff_subset.trans inter_subset_right) hne
    (isOpen_compl_singleton.mem_nhds (show -a ∈ {a}ᶜ from hneg)) hs hsp hj
  exact ⟨c,M,η,hc,hM,hi,hη,hm,h₁,h₂⟩

end TwoLink.External.Curve.Tube
