module

public import TwoLink.External.Sphere

/-!
# Finite generation of fundamental groups of compact cores

A compact locally path connected metric space with a simply connected
neighborhood of every point has finitely generated fundamental group.
We construct a finite family of path classes by taking a sufficiently
fine finite cover and adjoining paths from one basepoint to its centers.
The argument does not require connected intersections between charts.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup
open scoped Topology

namespace FiniteCover

variable {X : Type} [TopologicalSpace X] {a x y z : X}

/-- Turn an unbased path into a loop using paths from the chosen basepoint. -/
def close (u : Path a x) (v : Path a y) (p : Path.Homotopic.Quotient x y) :
    FundamentalGroup X a := fromPath (((pathClass u).trans p).trans (pathClass v).symm)

theorem close_trans (u : Path a x) (v : Path a y) (w : Path a z)
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    close u w (p.trans q) = close v w q * close u v p := by
  rw [close, close, close, FundamentalGroup.mul_def]
  apply congrArg (fromPath (x := a))
  change _ = (((pathClass u).trans p).trans (pathClass v).symm).trans
    (((pathClass v).trans q).trans (pathClass w).symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (pathClass v).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem top_of_close (H : Subgroup (FundamentalGroup X a)) (u : Path a a)
    (h : ∀ p : Path a a, close u u (pathClass p) ∈ H) : H = ⊤ := by
  apply H.eq_top_iff'.mpr
  intro g
  let c := fromPath (pathClass u)
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective ((c * g * c⁻¹).toPath)
  have h' := h p
  rw [hp] at h'
  change c⁻¹ * ((c * g * c⁻¹) * c) ∈ H at h'
  simpa [mul_assoc] using h'

theorem close_extend {s t : X} (u : Path a s) (v : Path a t) (r : Path s x) (l : Path t y)
    (p : Path x y) :
    close (u.trans r) (v.trans l) (pathClass p) =
      close u v (pathClass ((r.trans p).trans l.symm)) := by
  rw [close, close, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- Each member of the finite cover is path connected. Its neighbors
together fit in one simply connected chart. -/
theorem fg [PathConnectedSpace X] {Y : Type} [TopologicalSpace Y] {ι : Type} [Finite ι]
    (f : C(Y,X)) (a : Y)
    (hl : ∀ p : Path (f a) (f a), ∃ q : Path a a, p.Homotopic (q.map f.continuous))
    (U W : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, f x ∈ U i)
    (hp : ∀ i, IsPathConnected (U i)) (hs : ∀ i, IsSimplyConnected (W i))
    (hw : ∀ i j, (U i ∩ U j).Nonempty → U j ⊆ W i) :
    Group.FG (FundamentalGroup X (f a)) := by
  choose c hcenter using fun i => (hp i).nonempty
  let r := fun i => PathConnectedSpace.somePath (f a) (c i)
  let edges (i j k : ι) := {g | ∃ p : Path (c i) (c j), Set.range p ⊆ W k ∧
    g = close (r i) (r j) (pathClass p)}
  let S := ⋃ i, ⋃ j, ⋃ k, edges i j k
  refine Group.fg_iff.mpr ⟨S, ?_, ?_⟩
  · choose idx hi using fun x => hc x
    choose t ht using fun x => (hp (idx x)).joinedIn _ (hcenter (idx x)) _ (hi x)
    let u (x : Y) := (r (idx x)).trans (t x)
    apply top_of_close _ (u a)
    intro p
    obtain ⟨p₀, hp₀⟩ := hl p
    rw [Path.Homotopic.Quotient.eq.mpr hp₀, Path.Homotopic.Quotient.mk_map]
    apply path_induction (fun i => f ⁻¹' U i) (fun i => (ho i).preimage f.continuous) hc
      (fun x y q => close (u x) (u y) (q.map f) ∈ Subgroup.closure S) ?_ ?_ p₀
    · intro k x y q hq
      have hr : Set.range (q.map f.continuous) ⊆ U k := by
        rintro _ ⟨t,rfl⟩
        exact hq ⟨t,rfl⟩
      rw [← Path.Homotopic.Quotient.mk_map]
      apply Subgroup.subset_closure
      refine Set.mem_iUnion.mpr ⟨idx x, Set.mem_iUnion.mpr ⟨idx y,
        Set.mem_iUnion.mpr ⟨k, ((t x).trans (q.map f.continuous)).trans (t y).symm, ?_,
          close_extend _ _ _ _ _⟩⟩⟩
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      have hx : f x ∈ U k := hq ⟨0,q.source⟩
      have hy : f y ∈ U k := hq ⟨1,q.target⟩
      exact Set.union_subset (Set.union_subset
        ((Set.range_subset_iff.mpr (ht x)).trans (hw k (idx x) ⟨f x,hx,hi x⟩))
        (hr.trans (hw k k ⟨f x,hx,hx⟩)))
        ((Set.range_subset_iff.mpr (ht y)).trans (hw k (idx y) ⟨f y,hy,hi y⟩))
    · intro x y z p q hp hq
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map,
        Path.Homotopic.Quotient.mk_map, close_trans _ (u y)]
      exact (Subgroup.closure S).mul_mem hq hp
  · apply Set.finite_iUnion
    intro i
    apply Set.finite_iUnion
    intro j
    apply Set.finite_iUnion
    intro k
    apply Set.Subsingleton.finite
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [paths_in_chart (hs k) p q hp hq]

end FiniteCover

/-- A compact source is enough. Its map must represent all based loop
classes. There is no local regularity hypothesis on the source. -/
theorem fg_of_compact_source_nhds {X Y : Type} [MetricSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (h : ∀ x : X, ∃ V : Set X, V ∈ 𝓝 x ∧ IsSimplyConnected V)
    (f : C(Y,X)) (a : Y)
    (hl : ∀ p : Path (f a) (f a), ∃ q : Path a a, p.Homotopic (q.map f.continuous)) :
    Group.FG (FundamentalGroup X (f a)) := by
  choose V hv hs using h
  have hc : Set.range f ⊆ ⋃ x, interior (V x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hv x)⟩
  have hk := isCompact_range f.continuous
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hk
    (fun _ => isOpen_interior) hc
  choose j hj using fun y => hball (f y) ⟨y,rfl⟩
  let U (y : Y) := pathComponentIn (Metric.ball (f y) (δ / 3)) (f y)
  have hy (y : Y) : f y ∈ Metric.ball (f y) (δ / 3) :=
    Metric.mem_ball_self (by positivity)
  have huo (y : Y) : IsOpen (U y) := Metric.isOpen_ball.pathComponentIn _
  have huc : Set.range f ⊆ ⋃ y, U y := by
    rintro _ ⟨y,rfl⟩
    exact Set.mem_iUnion.mpr ⟨y, mem_pathComponentIn_self (hy y)⟩
  obtain ⟨s, hcov⟩ := hk.elim_finite_subcover U huo huc
  refine FiniteCover.fg f a hl (ι := ↥s) (fun i => U i) (fun i => V (j i))
    (fun i => huo i) ?_ (fun i => isPathConnected_pathComponentIn (hy i))
    (fun i => hs _) ?_
  · intro x
    obtain ⟨y,hys,hyx⟩ := Set.mem_iUnion₂.mp (hcov ⟨x,rfl⟩)
    exact ⟨⟨y,hys⟩, hyx⟩
  · rintro i k ⟨x,hxi,hxk⟩ z hz
    apply interior_subset
    apply hj
    rw [Metric.mem_ball]
    have hdist {t : X} {y : Y} (ht : t ∈ U y) : dist t (f y) < δ / 3 :=
      Metric.mem_ball.mp (pathComponentIn_subset ht)
    linarith [dist_triangle z (f k) (f i), dist_triangle (f k) x (f i),
      dist_comm x (f k), hdist hxi, hdist hxk, hdist hz]

theorem fg_of_compact_source {X Y : Type} [MetricSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V)
    (f : C(Y,X)) (a : Y)
    (hl : ∀ p : Path (f a) (f a), ∃ q : Path a a, p.Homotopic (q.map f.continuous)) :
    Group.FG (FundamentalGroup X (f a)) := by
  apply fg_of_compact_source_nhds _ f a hl
  intro x
  obtain ⟨V,ho,hx,hs⟩ := h x
  exact ⟨V,ho.mem_nhds hx,hs⟩

/-- A chart ball gives a simply connected neighborhood, with no global
topological assumption on the manifold. -/
theorem chart_neighborhood {X : Type} [TopologicalSpace X] {d : ℕ}
    [ChartedSpace (E d) X] (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V := by
  let e := chartAt (E d) x
  have hx : x ∈ e.source := mem_chart_source (E d) x
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  refine ⟨e.symm '' Metric.ball (e x) ε,
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub,
    ⟨e x,Metric.mem_ball_self hε,e.left_inv hx⟩, ?_⟩
  have : ContractibleSpace ↥(Metric.ball (e x) ε) :=
    (convex_ball _ _).contractibleSpace ⟨e x, Metric.mem_ball_self hε⟩
  exact (e.symm.homeomorphOfImageSubsetSource hsub rfl).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The geometric input expected from pushing a punctured tubular
neighborhood out onto its boundary. It is enough that the homotopy fixes
one point and ends inside a compact subset. -/
def HasCompactCore (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Set X) (a : X) (g : C(X,X)), IsCompact K ∧ Set.range g ⊆ K ∧
    Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id X) g {a})

theorem fg_of_compact_core_nhds {X : Type} [MetricSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hn : ∀ x : X, ∃ V : Set X, V ∈ 𝓝 x ∧ IsSimplyConnected V)
    (h : HasCompactCore X) (x : X) :
    Group.FG (FundamentalGroup X x) := by
  obtain ⟨K,a,g,hk,hr,⟨H⟩⟩ := h
  have ha : g a = a := (H.eq_snd 0 (Set.mem_singleton a)).symm.trans
    (H.eq_fst 0 (Set.mem_singleton a))
  let b : K := ⟨a, hr ⟨a,ha⟩⟩
  let f : C(K,X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hfg : Group.FG (FundamentalGroup X (f b)) := by
    apply fg_of_compact_source_nhds hn f b
    intro p
    let q : Path b b :=
      ⟨⟨fun t => ⟨g (p t), hr ⟨p t,rfl⟩⟩,
        (g.continuous.comp p.continuous).subtype_mk _⟩,
        Subtype.ext ((congrArg g p.source).trans ha),
        Subtype.ext ((congrArg g p.target).trans ha)⟩
    refine ⟨q, ⟨{
      toFun := fun z => H (z.1, p z.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (p.continuous.comp continuous_snd))
      map_zero_left := fun t => H.toHomotopy.apply_zero (p t)
      map_one_left := fun t => H.toHomotopy.apply_one (p t)
      prop' := ?_ }⟩⟩
    intro t s hs
    apply H.eq_fst t (x := p s)
    rw [Set.mem_singleton_iff]
    rcases hs with rfl | hs
    · exact p.source
    rw [Set.mem_singleton_iff] at hs
    exact hs ▸ p.target
  let e := fundamentalGroupMulEquivOfPathConnected (f b) x
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

theorem fg_of_compact_core {X : Type} [MetricSpace X] [PathConnectedSpace X]
    (d : ℕ) [ChartedSpace (E d) X] (h : HasCompactCore X) (x : X) :
    Group.FG (FundamentalGroup X x) := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E d) X
  apply fg_of_compact_core_nhds _ h x
  intro y
  obtain ⟨V,ho,hy,hs⟩ := chart_neighborhood (d := d) y
  exact ⟨V,ho.mem_nhds hy,hs⟩

end TwoLink.External
