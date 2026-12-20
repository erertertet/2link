module

public import TwoLink.Ambient.Represent
public import TwoLink.External.GPSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The open image of an end collar

The normal form of the collar immersion is a linear inclusion between
two five-dimensional spaces. It is therefore an open map in charts.
Positive collar parameters give interior points of the region.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold unitInterval
open Function Set Filter Metric Manifold Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  {V : Set Y} (c : EndCollar X V)

theorem collar_open : Topology.IsOpenEmbedding c.c := by
  refine ⟨c.smooth.isEmbedding,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  let h := c.smooth.isImmersion.isImmersionAt x
  let A : (E 4 × ℝ) →L[ℝ] E 5 :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hi : Injective A := fun _ _ e => congrArg Prod.fst (h.equiv.injective e)
  have hs : Surjective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) ?_).mp hi
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self,
      finrank_euclideanSpace_fin]
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (c.c z) = A (h.domChart z) := by
    let model := (𝓡 4).prod (𝓘(ℝ,ℝ))
    have hz' : z ∈ (h.domChart.extend model).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend model).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend model).left_inv hz'] at hh
    exact hh
  have ho := A.isOpenMap hs _ h.domChart.open_target
  have hm : h.codChart (c.c x) ∈ A '' h.domChart.target :=
    ⟨h.domChart x,h.domChart.map_source h.mem_domChart_source,(he x h.mem_domChart_source).symm⟩
  have hn := (h.codChart.continuousAt h.mem_codChart_source).preimage_mem_nhds
    (ho.mem_nhds hm)
  filter_upwards [hn,h.codChart.open_source.mem_nhds h.mem_codChart_source] with y hy hy'
  obtain ⟨u,hu,hh⟩ := hy
  have hd := h.domChart.map_target hu
  refine ⟨h.domChart.symm u,h.codChart.injOn (h.source_subset_preimage_source hd) hy' ?_⟩
  rw [he _ hd,h.domChart.right_inv hu,hh]

theorem collar_interior (x : X) {t : ℝ} (ht : 0 < t) :
    c.c (x,t) ∈ interior V := by
  have ho := (collar_open c).isOpenMap _ (isOpen_univ.prod (isOpen_Ioi (a := (0:ℝ))))
  apply mem_interior.mpr
  refine ⟨_,?_,ho,⟨(x,t),⟨mem_univ _,ht⟩,rfl⟩⟩
  rintro _ ⟨⟨y,s⟩,hs,rfl⟩
  exact (c.inside y s).mpr (le_of_lt hs.2)


variable [Nonempty X] {K : Set S} {f : C(S,Y)}

/-- Move the points over a prescribed closed subset into the interior,
leaving every other point either fixed or in the interior. -/
theorem push_family (hf : ∀ x, f x ∈ V) (hK : IsClosed K)
    (hs : MapsTo f K (range c.c)) :
    ∃ H : ℝ × S → Y, Continuous H ∧ (∀ x, H (0,x) = f x) ∧
      ∀ t : ℝ, 0 < t → ∀ x, H (t,x) ∈ interior V ∨ (x ∉ K ∧ H (t,x) = f x) := by
  classical
  let e := (collar_open c).toOpenPartialHomeomorph c.c
  have ht : e.target = range c.c := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  let U := f ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage f.continuous
  have hsub : K ⊆ U := by unfold U; rw [ht]; exact hs
  obtain ⟨a,ha,hb,hbound⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
    (n := ⊤) hU.isClosed_compl hK (Set.disjoint_left.mpr fun _ hn hx => hn (hsub hx))
  let z := e.symm ∘ f
  let H (p : ℝ × S) :=
    if p.2 ∈ U then c.c ((z p.2).1,(z p.2).2 + p.1 * a p.2) else f p.2
  have he (x) (hx : x ∈ U) : c.c (z x) = f x := e.right_inv hx
  have hz (t : ℝ) (x : S) (h : t * a x = 0) : H (t,x) = f x := by
    by_cases hx : x ∈ U
    · simpa [H,hx,h] using he x hx
    · exact ite_eq_right hx
  refine ⟨H,?_,fun x => hz 0 x (zero_mul _),?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hx : p.2 ∈ U
    · have hc : ContinuousAt (fun q : ℝ × S => z q.2) p :=
        (e.symm.continuousAt hx).comp (f := fun q : ℝ × S => f q.2)
          (f.continuous.comp continuous_snd).continuousAt
      have hd := hc.fst.prodMk_nhds (hc.snd.add
        (continuous_fst.continuousAt.mul (a.contMDiff.continuous.comp continuous_snd).continuousAt))
      apply (c.smooth.contMDiff.continuous.continuousAt.comp hd).congr
      filter_upwards [continuous_snd.continuousAt.eventually (hU.mem_nhds hx)] with q hq
      exact (ite_eq_left hq).symm
    · have hnear := ha.filter_mono (nhds_le_nhdsSet (show p.2 ∈ Uᶜ from hx))
      apply (f.continuous.comp continuous_snd).continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually hnear] with q hq
      exact (hz q.1 q.2 (by rw [hq,mul_zero])).symm
  · intro t hpos x
    by_cases hx : a x = 0
    · exact Or.inr ⟨fun h => zero_ne_one (hx.symm.trans (hb.self_of_nhdsSet x h)),
        hz _ _ (by rw [hx,mul_zero])⟩
    have hu : x ∈ U := by
      by_contra h
      exact hx (ha.self_of_nhdsSet x h)
    have hc : 0 ≤ (z x).2 := (c.inside (z x).1 (z x).2).mp (by
      rw [Prod.mk.eta,he x hu]
      exact hf x)
    left
    unfold H
    rw [ite_eq_left hu]
    exact collar_interior c _ (add_pos_of_nonneg_of_pos hc
      (mul_pos hpos (lt_of_le_of_ne (hbound x).1 (Ne.symm hx))))


theorem push_closed {W : Set Y} (ho : IsOpen W) (hf : ∀ x, f x ∈ V ∩ W)
    (hK : IsClosed K) (hs : MapsTo f K (range c.c)) :
    ∃ g : C(S,Y), Deforms (Prod.snd ⁻¹' (V ∩ W)) f g ∧
      ∀ x, g x ∈ interior V ∨ (x ∉ K ∧ g x = f x) := by
  obtain ⟨H,hc,h₀,h⟩ := push_family c (fun x => (hf x).1) hK hs
  have hsub : {(0 : ℝ)} ×ˢ (univ : Set S) ⊆ H ⁻¹' W := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    change H (0,x) ∈ W
    rw [h₀]
    exact (hf x).2
  obtain ⟨A,B,hA,_,ha,hb,hu⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (ho.preimage hc) hsub
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (hA.mem_nhds (ha (mem_singleton 0)))
  let g : C(S,Y) := ⟨fun x => H (δ,x),hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,⟨{
    toFun := fun p => H ((p.1 : ℝ)*δ,p.2)
    continuous_toFun := hc.comp (by fun_prop)
    map_zero_left := fun x => by simp [h₀]
    map_one_left := fun x => by simp [g]
    prop' := ?_ }⟩,h δ hδ⟩
  intro t x
  change H ((t : ℝ)*δ,x) ∈ V ∩ W
  have hn := mul_nonneg t.property.1 hδ.le
  constructor
  · rcases hn.eq_or_lt with he | he
    · rw [← he,h₀]
      exact (hf x).1
    rcases h _ he x with hi | hi
    · exact interior_subset hi
    · rw [hi.2]
      exact (hf x).1
  · have ht : (t : ℝ)*δ ∈ closedBall (0 : ℝ) δ := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hn]
      exact mul_le_of_le_one_left hδ.le t.property.2
    exact hu ⟨hd ht,hb (mem_univ x)⟩

/-- Push into a region covered at its boundary by two collars. Compactness
of the source keeps the homotopy inside an arbitrary open avoidance set. -/
theorem push_interior (c₀ c₁ : EndCollar X V)
    (hbd : frontier V ⊆ range c₀.c ∪ range c₁.c)
    {W : Set Y} (ho : IsOpen W) (hf : ∀ x, f x ∈ V ∩ W) :
    ∃ g : C(S,Y), Deforms (Prod.snd ⁻¹' (V ∩ W)) f g ∧ ∀ x, g x ∈ interior V ∩ W := by
  let K := (f ⁻¹' (interior V ∪ range c₁.c))ᶜ
  have hc : IsClosed K := ((isOpen_interior.union (collar_open c₁).isOpen_range).preimage
    f.continuous).isClosed_compl
  have hs : MapsTo f K (range c₀.c) := by
    intro x hx
    have hb : f x ∈ frontier V := ⟨subset_closure (hf x).1,fun h => hx (Or.inl h)⟩
    exact (hbd hb).resolve_right (fun h => hx (Or.inr h))
  obtain ⟨g,hg,hg'⟩ := push_closed c₀ ho hf hc hs
  have hK : IsClosed (g ⁻¹' interior V)ᶜ := (isOpen_interior.preimage g.continuous).isClosed_compl
  have hs' : MapsTo g (g ⁻¹' interior V)ᶜ (range c₁.c) := by
    intro x hx
    obtain ⟨hn,he⟩ := (hg' x).resolve_left hx
    have hh : f x ∈ interior V ∪ range c₁.c := not_not.mp hn
    rw [← he] at hh
    exact hh.resolve_left hx
  obtain ⟨k,hk,hk'⟩ := push_closed c₁ ho (f := g) (fun x => endpoint hg x) hK hs'
  refine ⟨k,hg.trans hk,fun x => ⟨?_,(endpoint hk x).2⟩⟩
  rcases hk' x with h | ⟨hn,he⟩
  · exact h
  · rw [he]
    exact not_not.mp hn

end TwoLink.External.GP
