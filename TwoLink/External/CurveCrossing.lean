module

public import TwoLink.External.CurveTube

/-!
# Labels at a crossing of two circles

If a locally constant label detects the side of the second circle,
it has no jump across the first circle. Near a crossing, use the two
normal coordinates and approach the second circle on vertical lines.
Then propagate equality of the two labels around the first circle.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Filter Topology Function

variable {X : Type} [TopologicalSpace X] (T U : Tube X)

def CrossingAt (p : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℝ × ℝ), p ∈ e.source ∧
    ∀ᶠ z in 𝓝 p, e z = (T.scalar z,U.scalar z)

def Crosses : Prop := ∀ p ∈ T.trace ∩ U.trace, T.CrossingAt U p

def Regular (f : X → Bool) : Prop :=
  LocalOn (T.traceᶜ ∩ U.traceᶜ) f ∧
    ∀ x ∈ T.traceᶜ ∩ U.trace, ∀ s, U.Germ f s x s

variable {T U} {p : X} {f : X → Bool}

lemma Regular.vertical (hf : T.Regular U f) {l u : ℝ} (hi : 0 ∈ Ioo l u)
    {g : ℝ → X} (hc : ContinuousOn g (Ioo l u))
    (hT : ∀ v ∈ Ioo l u, g v ∉ T.trace) (hU : ∀ v ∈ Ioo l u, g v ∈ range U.map)
    (hg : ∀ v ∈ Ioo l u, U.scalar (g v) = v) {s : Bool} {v : ℝ}
    (hv : v ∈ Ioo l u) (hs : v ∈ half s) :
    f (g v) = s := by
  have he := hf.2 _ ⟨hT 0 hi,(U.scalar_zero (hU 0 hi)).mp (hg 0 hi)⟩ s
  have hh := (hc.continuousAt (isOpen_Ioo.mem_nhds hi)).eventually he
  obtain ⟨w,⟨hw,hw'⟩,hws⟩ := half_near s (inter_mem (isOpen_Ioo.mem_nhds hi) hh)
  have hsub : g '' (Ioo l u ∩ half s) ⊆ T.traceᶜ ∩ U.traceᶜ := by
    rintro _ ⟨a,⟨ha,has⟩,rfl⟩
    exact ⟨hT _ ha,fun h => half_ne has ((hg _ ha).symm.trans (U.scalar_core h))⟩
  have hpre := (half_connected (l := l) (u := u) s).image g (hc.mono inter_subset_left)
  exact ((hf.1.mono hsub).constant hpre ⟨v,⟨hv,hs⟩,rfl⟩
    ⟨w,⟨hw,hws⟩,rfl⟩).trans (hw' ((hg _ hw).symm ▸ hws))

lemma Regular.corner (hf : T.Regular U f) (hc : T.CrossingAt U p)
    (hp : p ∈ T.trace ∩ U.trace) :
    ∀ᶠ z in 𝓝 p, z ∉ T.trace → ∀ s, U.scalar z ∈ half s → f z = s := by
  obtain ⟨e,hs,he⟩ := hc
  have ht := e.map_source hs
  have hz : e p = (0,0) := by
    rw [he.self_of_nhds,T.scalar_core hp.1,U.scalar_core hp.2]
  have hg : ∀ᶠ w in 𝓝 ((0,0) : ℝ × ℝ), w ∈ e.target ∧ e.symm w ∈ range T.map ∧
      e.symm w ∈ range U.map ∧ (T.scalar (e.symm w), U.scalar (e.symm w)) = w := by
    rw [← hz]
    have hc := e.continuousAt_symm ht
    unfold ContinuousAt at hc
    rw [e.left_inv hs] at hc
    filter_upwards [e.open_target.mem_nhds ht,
      hc.eventually (T.emb.isOpen_range.mem_nhds (T.trace_subset hp.1)),
      hc.eventually (U.emb.isOpen_range.mem_nhds (U.trace_subset hp.2)),hc.eventually he]
      with w hw hT hU h
    exact ⟨hw,hT,hU,h.symm.trans (e.right_inv hw)⟩
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨l,u,hi,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  have H := prod_mem_nhds hV (isOpen_Ioo.mem_nhds hi)
  rw [← hz] at H
  filter_upwards [e.open_source.mem_nhds hs,he,(e.continuousAt hs).eventually H]
    with z hsz hez hz' hn s hside
  let g (t : ℝ) := e.symm (T.scalar z,t)
  rw [hez] at hz'
  have hgs (t) (ht : t ∈ Ioo l u) : (T.scalar z,t) ∈ e.target ∧ g t ∈ range T.map ∧
      g t ∈ range U.map ∧ (T.scalar (g t),U.scalar (g t)) = (T.scalar z,t) :=
    h ⟨hz'.1,hw ht⟩
  have hgz : g (U.scalar z) = z := by
    unfold g
    rw [← hez,e.left_inv hsz]
  have hne : T.scalar z ≠ 0 := ((T.scalar_zero (hgz ▸ (hgs _ hz'.2).2.1)).not.mpr hn)
  have hc : ContinuousOn g (Ioo l u) :=
    e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => (hgs t ht).1
  have hT (t) (ht : t ∈ Ioo l u) : g t ∉ T.trace :=
    fun h' => hne ((congrArg Prod.fst (hgs _ ht).2.2.2).symm.trans (T.scalar_core h'))
  exact (congrArg f hgz).symm.trans (hf.vertical hi hc hT
    (fun _ ht => (hgs _ ht).2.2.1) (fun _ ht => congrArg Prod.snd (hgs _ ht).2.2.2) hz'.2 hside)


lemma Regular.no_jump_near (hf : T.Regular U f) (hc : T.CrossingAt U p)
    (hp : p ∈ T.trace ∩ U.trace) :
    ∀ᶠ x in 𝓝 p, x ∈ U.traceᶜ ∩ T.trace → T.side f true x = T.side f false x := by
  filter_upwards [(hf.corner hc hp).eventually_nhds,
    U.emb.isOpen_range.mem_nhds (U.trace_subset hp.2)] with x h hU hx
  obtain ⟨s,hs⟩ : ∃ s, U.scalar x ∈ half s := by
    rcases lt_or_gt_of_ne ((U.scalar_zero hU).not.mpr hx.1) with hh | hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  have he (r : Bool) : T.Germ f r x s := by
    filter_upwards [h,(U.scalar_continuous hU).eventually ((half_open s).mem_nhds hs)]
      with z hz hzs hr
    exact hz (fun h' => half_ne hr (T.scalar_core h')) _ hzs
  exact (T.side_eq hx.2 (he true)).trans (T.side_eq hx.2 (he false)).symm

lemma Regular.no_jump [T2Space X] (hf : T.Regular U f) (hc : T.Crosses U)
    (he : (T.trace ∩ U.trace).Nonempty) :
    ∀ x ∈ U.traceᶜ ∩ T.trace, T.side f true x = T.side f false x := by
  let good := fun x => x ∉ U.trace → T.side f true x = T.side f false x
  have hl : LocalOn T.trace good := by
    intro a ha
    by_cases hu : a ∈ U.trace
    · filter_upwards [hf.no_jump_near (hc a ⟨ha,hu⟩) ⟨ha,hu⟩] with b hb ht
      exact propext ⟨fun _ hn => (hn hu).elim,fun _ hn => hb ⟨hn,ht⟩⟩
    · have h' : LocalOn (U.traceᶜ ∩ T.traceᶜ) f := inter_comm T.traceᶜ U.traceᶜ ▸ hf.1
      filter_upwards [U.open_compl.mem_nhds hu,
        T.side_local U.open_compl h' true a ⟨hu,ha⟩,
        T.side_local U.open_compl h' false a ⟨hu,ha⟩] with b hb hp hn ht
      unfold good
      rw [hp ⟨hb,ht⟩,hn ⟨hb,ht⟩]
      simp only [show b ∉ U.trace from hb,hu,not_false_eq_true]
  obtain ⟨a,ha,hu⟩ := he
  intro x hx
  exact (show good x by rw [hl.constant T.trace_connected hx.2 ha]; exact fun h => (h hu).elim) hx.1

/-- A region on the positive side of the second circle must also
touch its negative side. Otherwise the two sides would be separated
in the complement of that circle. -/
theorem not_regular [T2Space X] (hc : T.Crosses U) (he : (T.trace ∩ U.trace).Nonempty)
    (hu : IsPreconnected U.traceᶜ) (hy : (T.traceᶜ ∩ U.trace).Nonempty) : ¬ T.Regular U f := by
  intro hf
  have h' : LocalOn (U.traceᶜ ∩ T.traceᶜ) f := inter_comm T.traceᶜ U.traceᶜ ▸ hf.1
  obtain ⟨y,hy⟩ := hy
  have h (s : Bool) : ∃ z ∈ U.traceᶜ ∩ T.traceᶜ, f z = s := by
    obtain ⟨z,⟨hT,hg⟩,hs⟩ := U.near hy.2 s
      ((T.open_compl.eventually_mem hy.1).and (hf.2 y hy s))
    exact ⟨z,⟨fun hm => half_ne hs (U.scalar_core hm),hT⟩,hg hs⟩
  obtain ⟨z,hz,hze⟩ := h true
  obtain ⟨w,hw,hwe⟩ := h false
  have eq := T.no_jump U.open_compl hu h' (hf.no_jump hc he) hz hw
  exact (by decide : true ≠ false) (hze.symm.trans (eq.trans hwe))

end TwoLink.External.Curve.Tube
