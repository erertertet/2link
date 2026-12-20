module

public import TwoLink.External.ThomBoundary

/-!
# Local product coordinates for a link component

The two missing directions in the chart of an immersion can be
identified with the Euclidean plane. By separation of compact
components, in a sufficiently small chart the entire link is cut out
by the vanishing of these two coordinates.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open Function Set Filter Metric Topology Ambient Manifold
open scoped Topology Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} (L : Ambient.Link X m)

theorem two_directions (i : Fin m) (x : Sphere 2) :
    IsImmersionAtOfComplement (E 2) (𝓡 2) (𝓡 4) ∞ (L.sphere i) x := by
  have h := (L.smooth i).isImmersion.isImmersionAt x
  let _ : FiniteDimensional ℝ (E 2 × h.complement) :=
    FiniteDimensional.of_injective h.equiv.toLinearEquiv.toLinearMap h.equiv.injective
  let _ : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (E 2) _) LinearMap.inr_injective
  have hd : Module.finrank ℝ h.complement = Module.finrank ℝ (E 2) := by
    have he := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at he
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨T⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd
  exact (IsImmersionAtOfComplement.congr_F T).mp h.isImmersionAtOfComplement_complement

lemma local_sphere [T2Space X] (i : Fin m) (x : Sphere 2) {U : Set (Sphere 2)}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 (L.sphere i x), y ∈ L.carrier → ∃ u ∈ U, L.sphere i u = y := by
  let B (j : Fin m) := {u | j = i → u ∉ U}
  have hc (j : Fin m) : IsCompact (B j) := by
    by_cases h : j = i
    · simp only [B,h,forall_const]
      exact hU.isClosed_compl.isCompact
    · simpa [B,h] using (isCompact_univ (X := Sphere 2))
  let K := ⋃ j, L.sphere j '' B j
  have hk : IsClosed K :=
    (isCompact_iUnion fun j => (hc j).image (L.smooth j).contMDiff.continuous).isClosed
  have hn : L.sphere i x ∉ K := by
    intro h
    obtain ⟨j,u,hu,he⟩ := mem_iUnion.mp h
    by_cases hj : j = i
    · subst j
      exact hu rfl (((L.smooth i).isEmbedding.injective he).symm ▸ hx)
    · exact disjoint_left.mp (L.disjoint hj) ⟨u,he⟩ ⟨x,rfl⟩
  filter_upwards [hk.isOpen_compl.mem_nhds hn] with y hy
  intro h
  obtain ⟨j,u,he⟩ := mem_iUnion.mp h
  have hd : ¬ (j = i → u ∉ U) := fun hb => hy (mem_iUnion.mpr ⟨j,u,hb,he⟩)
  obtain rfl : j = i := by by_contra h; exact hd fun e => (h e).elim
  exact ⟨u,by by_contra h; exact hd fun _ => h,he⟩

theorem sphere_chart [T2Space X] (i : Fin m) (x : Sphere 2) :
    ∃ (e : OpenPartialHomeomorph (E 2 × E 2) X) (a : E 2), (a,0) ∈ e.source ∧
      e (a,0) = L.sphere i x ∧ ∀ᶠ p in 𝓝 (a,(0 : E 2)), e p ∈ L.carrierᶜ ↔ p.2 ≠ 0 := by
  have h := two_directions L i x
  let c := h.domChart
  let d := h.codChart
  let e := h.equiv.toHomeomorph.toOpenPartialHomeomorph.trans d.symm
  have hx : x ∈ c.source := h.mem_domChart_source
  have hchart (u : Sphere 2) (hu : u ∈ c.source) :
      (c u,(0 : E 2)) ∈ e.source ∧ e (c u,0) = L.sphere i u := by
    have hm := h.source_subset_preimage_source hu
    change L.sphere i u ∈ d.source at hm
    have he := h.writtenInCharts (show c u ∈ (h.domChart.extend (𝓡 2)).target by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨c.map_source hu, c u,rfl⟩)
    change d (L.sphere i (c.symm (c u))) = h.equiv (c u,0) at he
    rw [c.left_inv hu] at he
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · change h.equiv (c u,0) ∈ d.target
      rw [← he]
      exact d.map_source hm
    · change d.symm (h.equiv (c u,0)) = _
      rw [← he,d.left_inv hm]
  obtain ⟨hs,he⟩ := hchart x hx
  refine ⟨e,c x,hs,he,?_⟩
  have hl := local_sphere L i x c.open_source hx
  rw [← he] at hl
  have hf : Tendsto Prod.fst (𝓝 (c x,(0 : E 2))) (𝓝 (c x)) := continuous_fst.continuousAt
  filter_upwards [(e.continuousAt hs).eventually hl,e.open_source.eventually_mem hs,
    hf.eventually (c.open_target.eventually_mem (c.map_source hx))] with p hp hm ht
  constructor
  · intro ho hz
    have hzero := (hchart _ (c.map_target ht)).2
    rw [c.right_inv ht,← hz] at hzero
    exact ho (mem_iUnion.mpr ⟨i,c.symm p.1,hzero.symm⟩)
  · intro hn hmem
    obtain ⟨u,hu,he⟩ := hp hmem
    obtain ⟨hs,he'⟩ := hchart u hu
    exact hn (congrArg Prod.snd (e.injOn hm hs (he'.trans he).symm))

variable {L} {V : Cobordism X}

theorem boundary_model (F : V.Filling L) (i : Fin m) (x : Sphere 2) :
    Nonempty (Thom.Model V.region (GP.clear F)
      (Thom.point F i x.val (sphere_subset_closedBall x.property)) (E 2 × ℝ)) := by
  let _ := V.hausdorff
  have : T2Space X := (Thom.incoming_embedding V).t2Space
  obtain ⟨c,a,ha,hc,ho⟩ := sphere_chart L i x
  let p := ((a,(0 : ℝ)),(0 : E 2))
  let d := Thom.swap.toOpenPartialHomeomorph.trans (c.prod (OpenPartialHomeomorph.refl ℝ))
  have hd : p ∈ d.source := ⟨mem_univ _,ha,mem_univ _⟩
  have : Nonempty (X × ℝ) := ⟨(L.sphere i x,0)⟩
  let e := d.trans ((GP.collar_open V.incoming).toOpenPartialHomeomorph V.incoming.c)
  have he : p ∈ e.source := ⟨hd,mem_univ _⟩
  have hcenter : d p = (L.sphere i x,(0 : ℝ)) := Prod.ext hc rfl
  have hce : e p = F.disk i x := by
    change V.incoming.c (d p) = _
    rw [hcenter,F.boundary]
  have hconv : Convex ℝ {u : E 2 × ℝ | 0 ≤ u.2} :=
    convex_halfSpace_ge (LinearMap.snd ℝ (E 2) ℝ).isLinear 0
  refine ⟨⟨e,p.1,he,hce,_,hconv,Eventually.of_forall
    (fun q => V.incoming.inside (d q).1 (d q).2),?_⟩⟩
  have h := Thom.collar_off F i x
  rw [← hcenter] at h
  have ht : Tendsto (fun q : (E 2 × ℝ) × E 2 => (q.1.1,q.2)) (𝓝 p) (𝓝 (a,(0 : E 2))) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  filter_upwards [(d.continuousAt hd).eventually h,ht.eventually ho] with q hq hq'
  intro hp
  exact (hq hp).trans hq'

end TwoLink.External.Exterior
