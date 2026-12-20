module

public import TwoLink.External.ThomInitial

/-!
# Restricting completion charts to the actual cobordism

The tangential domain is either all of Euclidean three-space or a
closed half-space. Arbitrarily small product neighborhoods result
from intersecting an open ball with this domain.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Set Topology Metric Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U W : Set X} {R O : Set Y}

theorem restrict_open (e : OpenPartialHomeomorph X Y) (ho : IsOpen W) (hs : W ⊆ e.source)
    (hu : U = W ∩ e ⁻¹' R) (h : ∀ x : U, e x.val ∈ R) :
    IsOpenEmbedding (fun x : U => (⟨e x.val,h x⟩ : R)) := by
  let j : U → e.source := fun x => ⟨x.val,hs ((hu ▸ x.property : x.val ∈ W ∩ e ⁻¹' R).1)⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have he : IsEmbedding (fun x : U => e x.val) := e.isOpenEmbedding_restrict.isEmbedding.comp hj
  refine ⟨he.codRestrict R h,?_⟩
  have eq : range (fun x : U => (⟨e x.val,h x⟩ : R)) = Subtype.val ⁻¹' (e '' W) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      have hx := hu.subset x.property
      exact ⟨x.val,hx.1,rfl⟩
    · rintro ⟨x,hx,hxy⟩
      have hxu : x ∈ U := by rw [hu]; exact ⟨hx,show e x ∈ R from hxy.symm ▸ y.property⟩
      exact ⟨⟨x,hxu⟩,Subtype.ext hxy⟩
  rw [eq]
  exact (e.isOpen_image_of_subset_source ho hs).preimage continuous_subtypeVal

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure Model (R O : Set Y) (x : R) (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] where
  e : OpenPartialHomeomorph (M × E 2) Y
  a : M
  source : (a,0) ∈ e.source
  center : e (a,0) = x.val
  S : Set M
  convex : Convex ℝ S
  inside : ∀ᶠ p in 𝓝 (a,(0 : E 2)), e p ∈ R ↔ p.1 ∈ S
  outside : ∀ᶠ p in 𝓝 (a,(0 : E 2)), p.1 ∈ S → (e p ∈ O ↔ p.2 ≠ 0)

namespace Model

variable {x : R} (m : Model R O x M)

def body (r : ℝ) := (ball m.a r ∩ m.S) ×ˢ ball (0 : E 2) r

def good (r : ℝ) := 0 < r ∧ ball (m.a,(0 : E 2)) r ⊆ m.e.source ∧
  (∀ p ∈ ball (m.a,(0 : E 2)) r, m.e p ∈ R ↔ p.1 ∈ m.S) ∧
  (∀ p ∈ m.body r, m.e p ∈ O ↔ p.2 ≠ 0)

theorem mem_body {r : ℝ} (p : M × E 2) :
    p ∈ m.body r ↔ p ∈ ball (m.a,(0 : E 2)) r ∧ p.1 ∈ m.S := by
  simp only [body,mem_prod,mem_inter_iff,mem_ball,Prod.dist_eq,max_lt_iff]
  tauto

theorem center_mem : m.a ∈ m.S :=
  m.inside.self_of_nhds.mp (m.center.symm ▸ x.property)

theorem choose_radius {U : Set R} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ r, m.good r ∧ ∀ p ∈ m.body r, ∀ h, (⟨m.e p,h⟩ : R) ∈ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  have hV' : V ∈ 𝓝 (m.e (m.a,0)) := by rw [m.center]; exact hV.mem_nhds hx
  have hn : ∀ᶠ p in 𝓝 (m.a,(0 : E 2)), p ∈ m.e.source ∧ (m.e p ∈ R ↔ p.1 ∈ m.S) ∧
      (p.1 ∈ m.S → (m.e p ∈ O ↔ p.2 ≠ 0)) ∧ m.e p ∈ V := by
    filter_upwards [m.e.open_source.mem_nhds m.source,m.inside,m.outside,
      (m.e.continuousAt m.source).preimage_mem_nhds hV'] with p hp hi ho hv
    exact ⟨hp,hi,ho,hv⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r,⟨hr,fun _ h => (hs h).1,fun _ h => (hs h).2.1,fun p hp => ?_⟩,fun p hp _ => ?_⟩
  · obtain ⟨a,b⟩ := (m.mem_body p).mp hp
    exact (hs a).2.2.1 b
  · exact (hs ((m.mem_body p).mp hp).1).2.2.2

def box {r : ℝ} (h : m.good r) : Box ((Subtype.val : R → Y) ⁻¹' O) M :=
  let hi (p : m.body r) := (m.mem_body p.val).mp p.property
  let he (p : m.body r) : m.e p.val ∈ R := (h.2.2.1 p.val (hi p).1).mpr (hi p).2
  Box.product ((convex_ball _ _).inter m.convex)
    ⟨m.a,mem_ball_self h.1,m.center_mem⟩ h.1
    (restrict_open (U := m.body r) m.e isOpen_ball h.2.1 (by
      ext p
      rw [m.mem_body,mem_inter_iff,mem_preimage]
      exact and_congr_right fun hp => (h.2.2.1 p hp).symm) he)
    (fun p => h.2.2.2 p.val p.property)

theorem box_center {r : ℝ} (h : m.good r) : x ∈ range (m.box h).map :=
  ⟨⟨(m.a,0),⟨mem_ball_self h.1,m.center_mem⟩,mem_ball_self h.1⟩,Subtype.ext m.center⟩

include m in
theorem flat : Flat ((Subtype.val : R → Y) ⁻¹' O) x := by
  intro U hu hx
  obtain ⟨r,hr,h⟩ := m.choose_radius hu hx
  let B := m.box hr
  exact ⟨_,B.embedding.isOpen_range,m.box_center hr,
    range_subset_iff.mpr fun p => h _ p.property _,B.contractible,B.connected,B.shrink⟩

theorem end_initial (L : Model R O x (M × ℝ)) (ha : L.a.2 = 0)
    (hs : L.S = {u | 0 ≤ u.2}) {D : Set R}
    (he : ∀ p h, (⟨L.e p,h⟩ : R) ∈ D ↔ p.1.2 = 0) :
    Initial ((Subtype.val : R → Y) ⁻¹' O) D x := by
  obtain ⟨r,hr,_⟩ := L.choose_radius isOpen_univ (mem_univ _)
  apply (L.box hr).initial (L.box_center hr) _ (fun p => he p.val _)
  intro p
  change ((p.val.1.1,(0 : ℝ)),p.val.2) ∈ L.body r
  refine ⟨⟨?_,?_⟩,p.property.2⟩
  · have ht := p.property.1.1
    change p.val.1 ∈ ball L.a r at ht
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at ht
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ht.1,by simpa only [ha,dist_self] using hr.1⟩
  · rw [hs]
    exact le_refl (0:ℝ)

end Model

end TwoLink.External.Thom
