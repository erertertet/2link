module

public import TwoLink.External.CurveRegion

/-!
# A path across opposite sides on different arcs

For two nonseparating two-sided circles with at least two crossings,
a complementary region meets opposite sides of the second circle
along distinct arcs. The endpoints may be taken at any sufficiently
small positive and negative offsets in the given tube.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Function Set Filter Topology

theorem circle_disconnect {S : Set (Sphere 1)} (hf : S.Finite) {a b : Sphere 1}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ x ∈ Sᶜ, ∃ y ∈ Sᶜ, ¬ JoinedIn Sᶜ x y := by
  let : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  let L : E 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin,Module.finrank_self])
  let e := (stereographic' 1 b).transHomeomorph L.toHomeomorph
  have hs : e.source = {b}ᶜ := by simp [e]
  have ht (x : ℝ) : x ∈ e.target := by simp [e]
  have hsub : Sᶜ ⊆ e.source := by
    rw [hs]
    exact compl_subset_compl.mpr (singleton_subset_iff.mpr hb)
  obtain ⟨l,hl⟩ := (hf.image e).bddBelow
  obtain ⟨u,hu⟩ := (hf.image e).bddAbove
  obtain ⟨x,hx⟩ := exists_lt l
  obtain ⟨y,hy⟩ := exists_gt u
  have h₁ : e.symm x ∈ Sᶜ := fun h => hx.not_ge (hl ⟨_,h,e.right_inv (ht x)⟩)
  have h₂ : e.symm y ∈ Sᶜ := fun h => hy.not_ge (hu ⟨_,h,e.right_inv (ht y)⟩)
  refine ⟨_,h₁,_,h₂,fun hj => ?_⟩
  have hc := (isPathConnected_pathComponentIn h₁).isConnected.isPreconnected
  have ha' : e a ∈ Icc (e (e.symm x)) (e (e.symm y)) := by
    rw [e.right_inv (ht _),e.right_inv (ht _)]
    exact ⟨hx.le.trans (hl (mem_image_of_mem _ ha)),(hu (mem_image_of_mem _ ha)).trans hy.le⟩
  obtain ⟨z,hz,he⟩ := hc.intermediate_value (mem_pathComponentIn_self h₁) hj
    (e.continuousOn.mono (pathComponentIn_subset.trans hsub)) ha'
  have hz' := pathComponentIn_subset hz
  exact hz' ((e.injOn (hsub hz') (hs.symm ▸ hab) he).symm ▸ ha)

namespace Tube

variable {X : Type} [TopologicalSpace X] {T U : Tube X}

theorem separateArcs (hn : 1 < (T.trace ∩ U.trace).ncard) : U.SeparateArcs T := by
  have hf := finite_of_ncard_pos (lt_trans zero_lt_one hn)
  obtain ⟨_,⟨ha,⟨a,rfl⟩⟩,_,⟨hb,⟨b,rfl⟩⟩,hne⟩ := (one_lt_ncard hf).mp hn
  let S := U.core ⁻¹' (T.trace ∩ U.trace)
  have hS : U.gaps T = Sᶜ := by
    ext z
    exact ⟨fun h hh => h hh.1,fun h hz => h ⟨hz,U.core_mem z⟩⟩
  unfold SeparateArcs
  rw [hS]
  exact circle_disconnect (hf.preimage U.core_injective.injOn)
    ⟨ha,U.core_mem a⟩ ⟨hb,U.core_mem b⟩ (fun h => hne (congrArg U.core h))

lemma offsets {P : X → Prop} {U : Tube X} {a : Sphere 1} {s : Bool}
    (h : ∀ᶠ z in 𝓝 (U.core a), U.scalar z ∈ half s → P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → t ∈ half s → P (U.map (a,t)) := by
  have hc : Continuous (fun t => U.map (a,t)) :=
    U.emb.continuous.comp (continuous_const.prodMk continuous_id)
  have he := hc.continuousAt (x := 0) |>.eventually h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r/2,half_pos hr,fun t ht hs => ?_⟩
  have ht' : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt ht (half_lt_self hr)
  exact hsub ht' ((U.scalar_map a t).symm ▸ hs)

variable [T2Space X] [LocallyPathConnectedSpace X]

theorem path (hc : T.Crosses U) (hn : 1 < (T.trace ∩ U.trace).ncard)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    ∃ a ∈ U.gaps T, ∃ b ∈ U.gaps T, ¬ JoinedIn (U.gaps T) a b ∧
      ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioc 0 r, ∀ v ∈ Ioc 0 r,
        JoinedIn (T.traceᶜ ∩ U.traceᶜ) (U.map (a,u)) (U.map (b,-v)) := by
  let S := T.traceᶜ ∩ U.traceᶜ
  have hS : IsOpen S := T.open_compl.inter U.open_compl
  let f := pathComponentIn S
  have hf : LocalOn S f := by
    intro x hx
    filter_upwards [(hS.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)]
      with y hy _
    exact pathComponentIn_congr hy
  have hp := lt_trans zero_lt_one hn
  obtain ⟨a,ha,b,hb,hab,he⟩ := distinct_matching hc
    ((ncard_pos (finite_of_ncard_pos hp)).mp hp) ht hu (separateArcs hn) hf
  have aux {a : Sphere 1} (ha : a ∈ U.gaps T) (s : Bool) :
      ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → t ∈ half s →
        U.map (a,t) ∈ S ∧ f (U.map (a,t)) = U.side f s (U.core a) := by
    apply offsets (P := fun z => z ∈ S ∧ f z = U.side f s (U.core a))
    filter_upwards [T.open_compl.mem_nhds ha,
      U.germ T.open_compl hf s (U.core_mem a) ha] with z hz hg hs
    exact ⟨⟨hz,fun h => half_ne hs (U.scalar_core h)⟩,hg hs⟩
  obtain ⟨r,hr,hr'⟩ := aux ha true
  obtain ⟨s,hs,hs'⟩ := aux hb false
  refine ⟨_,ha,_,hb,hab,min r s,lt_min hr hs,fun u hu v hv => ?_⟩
  have hu' := hr' u (by rw [abs_of_pos hu.1]; exact hu.2.trans (min_le_left _ _)) hu.1
  have hv' := hs' (-v) (by rw [abs_neg,abs_of_pos hv.1]; exact hv.2.trans (min_le_right _ _))
    (neg_neg_of_pos hv.1)
  have e : f (U.map (a,u)) = f (U.map (b,-v)) := hu'.2.trans (he.trans hv'.2.symm)
  change U.map (b,-v) ∈ f (U.map (a,u))
  rw [e]
  exact mem_pathComponentIn_self hv'.1

end Tube
end TwoLink.External.Curve
