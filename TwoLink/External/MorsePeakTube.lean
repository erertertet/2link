module

public import TwoLink.External.MorseStageCurve
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connectivity and the two faces of a one-handle

Deleting the two feet of a one-handle preserves connectedness.
Their complement is also the complement of the belt circle on
the upper level. The dual statement holds for a two-handle.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold SurgerySpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma preconnected_image (D : X ≃ₜ Y) (h : PreconnectedSpace X) : PreconnectedSpace Y :=
  ⟨by simpa [D.surjective.range_eq] using h.isPreconnected_univ.image D D.continuous.continuousOn⟩

lemma puncture {S : Set X} (hc : PreconnectedSpace X) (hd : Dense S)
    (hp : ∀ x ∉ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ S)) :
    IsPreconnected S := by
  intro U V hu hv hs ha hb
  have h : (univ : Set X) ⊆ closure (S ∩ U) ∪ closure (S ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left hs,hd.closure_eq]
  obtain ⟨x,_,h₁,h₂⟩ := isPreconnected_closed_iff.mp hc.isPreconnected_univ _ _
    isClosed_closure isClosed_closure h
    ⟨ha.choose,mem_univ _,subset_closure ha.choose_spec⟩
    ⟨hb.choose,mem_univ _,subset_closure hb.choose_spec⟩
  by_cases hx : x ∈ S
  · rcases hs hx with hl|hr
    · obtain ⟨z,hz,hz₁,hz₂⟩ := mem_closure_iff.mp h₂ U hu hl
      exact ⟨z,hz₁,hz,hz₂⟩
    obtain ⟨z,hz,hz₁,hz₂⟩ := mem_closure_iff.mp h₁ V hv hr
    exact ⟨z,hz₁,hz₂,hz⟩
  obtain ⟨W,hw,hx',hh⟩ := hp _ hx
  obtain ⟨z,hz,hz₁,hz₂⟩ := mem_closure_iff.mp h₁ W hw hx'
  obtain ⟨w,hw',hw₁,hw₂⟩ := mem_closure_iff.mp h₂ W hw hx'
  obtain ⟨q,hq,hq'⟩ := hh U V hu hv (inter_subset_right.trans hs)
    ⟨z,⟨hz,hz₁⟩,hz₂⟩ ⟨w,⟨hw',hw₁⟩,hw₂⟩
  exact ⟨q,hq.2,hq'⟩

lemma discrete_feet : DiscreteTopology (Sphere 0) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply Set.Finite.isDiscrete
  have hm : MapsTo (fun v : E 1 => v 0) (Metric.sphere 0 1) {1,-1} := by
    intro v hv
    have he : (v 0)^2 = (1:ℝ)^2 := by
      have he : ‖v‖^2 = (1:ℝ)^2 := by rw [show ‖v‖ = 1 by simpa using hv]
      simpa [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs] using he
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  apply Set.Finite.of_injOn hm _ (Set.finite_singleton _ |>.insert _)
  intro v _ u _ h
  ext i
  fin_cases i
  exact h

variable [T2Space X] {p q : ℕ}

lemma tube_dense (T : Tube X p q) : Dense (T.old : Set X) := by
  intro x
  by_cases hx : x ∈ range T.core
  · obtain ⟨a,rfl⟩ := hx
    let j (v : E (q+1)) := T.map (a,v)
    have hc : Continuous j := T.emb.continuous.comp (continuous_const.prodMk continuous_id)
    have hs : j '' {0}ᶜ ⊆ (T.old : Set X) := by
      rintro _ ⟨v,hv,rfl⟩
      exact T.map_mem_old.mpr hv
    exact closure_mono hs (image_closure_subset_closure_image hc ⟨0,dense_compl_singleton _ _,rfl⟩)
  exact subset_closure hx

lemma tube_complement (T : Tube X 0 1) (hc : PreconnectedSpace X) : PreconnectedSpace T.old := by
  let _ := discrete_feet
  apply isPreconnected_iff_preconnectedSpace.mp
  apply puncture hc (tube_dense T)
  intro x hx
  obtain ⟨a,rfl⟩ := not_not.mp (show x ∉ (range T.core)ᶜ from hx)
  let W := T.map '' ({a} ×ˢ univ)
  refine ⟨W,T.emb.isOpenMap _ ((isOpen_discrete _).prod isOpen_univ),
    ⟨(a,0),⟨rfl,mem_univ _⟩,rfl⟩,?_⟩
  let j (v : E 2) := T.map (a,v)
  have hj : Continuous j := T.emb.continuous.comp (continuous_const.prodMk continuous_id)
  have he : W ∩ (T.old : Set X) = j '' {0}ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨⟨b,v⟩,⟨hb,_⟩,rfl⟩,hv⟩
      have : b = a := hb
      subst b
      exact ⟨v,T.map_mem_old.mp hv,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨⟨(a,v),⟨rfl,mem_univ _⟩,rfl⟩,T.map_mem_old.mpr hv⟩
  rw [he]
  have hr : 1 < Module.rank ℝ (E 2) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  exact (isPathConnected_compl_singleton_of_one_lt_rank hr 0).isConnected.isPreconnected.image j
    hj.continuousOn

lemma tube_fill (T : Tube X p q) (h : PreconnectedSpace T.old) : PreconnectedSpace X := by
  constructor
  rw [← (tube_dense T).closure_eq]
  exact (isPreconnected_iff_preconnectedSpace.mpr h).closure


namespace Stage

variable [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X] {f : X → ℝ}

lemma curve_compl (T : Tube Y 1 0) : (curve T).traceᶜ = (range T.core)ᶜ := by
  have he : (curve T).core = T.core := funext (curve_core T)
  rw [Curve.Tube.trace,he]

lemma one_complement (A : Stage f 1 2) (hc : PreconnectedSpace A.A.Space) :
    PreconnectedSpace A.belt.old :=
  preconnected_image A.crossing.common.toHomeomorph
    (tube_complement A.crossing.lower.tube hc)

lemma two_complement (D : Stage f 2 1) (hc : PreconnectedSpace D.B.Space) :
    PreconnectedSpace D.attach.old :=
  preconnected_image D.crossing.common.toHomeomorph.symm
    (tube_complement D.crossing.upper.tube hc)

lemma one_forward (A : Stage f 1 2) (hc : PreconnectedSpace A.A.Space) :
    PreconnectedSpace A.B.Space :=
  tube_fill _ (A.one_complement hc)

lemma two_backward (D : Stage f 2 1) (hc : PreconnectedSpace D.B.Space) :
    PreconnectedSpace D.A.Space :=
  tube_fill _ (D.two_complement hc)

lemma belt_nonseparating (A : Stage f 1 2) (hc : PreconnectedSpace A.A.Space) :
    IsPreconnected A.beltCurve.traceᶜ := by
  rw [beltCurve,curve_compl]
  exact isPreconnected_iff_preconnectedSpace.mpr (A.one_complement hc)

lemma attach_nonseparating (D : Stage f 2 1) (hc : PreconnectedSpace D.B.Space) :
    IsPreconnected D.attachCurve.traceᶜ := by
  rw [attachCurve,curve_compl]
  exact isPreconnected_iff_preconnectedSpace.mpr (D.two_complement hc)

end Stage

end TwoLink.External.Morse
