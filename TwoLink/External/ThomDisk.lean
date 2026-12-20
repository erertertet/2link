module

public import TwoLink.External.ThomInverse
public import TwoLink.External.GPOutside

/-!
# Interior charts of an actual filling

Compactness and disjointness ensure a neighborhood of any disk point
misses all other disks and all distant parts of its own disk. In the
interior, combine this separation with the local inverse function
theorem to recognize exactly the complement of the zero section.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Set Topology Metric Filter Ambient
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X} (F : V.Filling L)

def point (i : Fin m) (x : E 3) (hx : x ∈ closedBall (0 : E 3) 1) : V.Space :=
  ⟨F.disk i x,F.into i hx⟩

def disk (i : Fin m) : C(↥(closedBall (0 : E 3) 1),V.Space) where
  toFun x := point F i x.val x.property
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (F.disk i)
      (closedBall 0 1) from fun x hx => (F.smooth i x hx).continuousAt.continuousWithinAt)) _

theorem range_inclusion :
    range F.inclusion = (Subtype.val : V.Space → V.Y) ⁻¹' GP.clear F := by
  ext y
  rw [mem_preimage,GP.outside_iff]
  exact ⟨by rintro ⟨p,rfl⟩; exact p.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩

theorem disk_not_outside (i : Fin m) (x : ↥(closedBall (0 : E 3) 1)) :
    disk F i x ∉ range F.inclusion := by
  rw [range_inclusion,mem_preimage,GP.outside_iff]
  exact fun h => h i x.val x.property rfl

theorem local_disk {i : Fin m} {x : E 3} (hx : x ∈ closedBall (0 : E 3) 1)
    {P : E 3 → Prop} (hp : ∀ᶠ u in 𝓝 x, P u) :
    ∀ᶠ y in 𝓝 (F.disk i x), y ∉ GP.clear F →
      ∃ u ∈ closedBall (0 : E 3) 1, P u ∧ F.disk i u = y := by
  let _ : T2Space V.Y := V.hausdorff
  obtain ⟨U,hs,ho,hu⟩ := _root_.mem_nhds_iff.mp hp
  let B (j : Fin m) := closedBall (0 : E 3) 1 ∩ {u | j = i → u ∉ U}
  have hc (j : Fin m) : IsCompact (B j) := by
    apply (isCompact_closedBall _ _).inter_right
    by_cases h : j = i
    · simp only [h,forall_const]
      exact ho.isClosed_compl
    · simp [h]
  let K := ⋃ j, F.disk j '' B j
  have hk : IsClosed K := (isCompact_iUnion fun j =>
    (hc j).image_of_continuousOn (f := F.disk j)
      (fun u h => (F.smooth j u h.1).continuousAt.continuousWithinAt)).isClosed
  have hn : F.disk i x ∉ K := by
    intro h
    obtain ⟨j,u,hu',he⟩ := mem_iUnion.mp h
    by_cases he' : j = i
    · subst j
      exact hu'.2 rfl ((F.inj i hu'.1 hx he).symm ▸ hu)
    · exact disjoint_left.mp (F.disjoint he') ⟨u,hu'.1,he⟩ ⟨x,hx,rfl⟩
  filter_upwards [hk.isOpen_compl.mem_nhds hn] with y hy
  intro h
  have hm : y ∈ ⋃ j, F.disk j '' closedBall (0 : E 3) 1 := not_not.mp h
  obtain ⟨j,u,hu',he⟩ := mem_iUnion.mp hm
  have hd : ¬ (j = i → u ∉ U) := fun h => hy (mem_iUnion.mpr ⟨j,u,⟨hu',h⟩,he⟩)
  have hji : j = i := by by_contra h; exact hd fun e => (h e).elim
  subst j
  exact ⟨u,hu',hs (by by_contra h; exact hd fun _ => h),he⟩

theorem interior_model {i : Fin m} {x : E 3} (hx : x ∈ ball (0 : E 3) 1) :
    Nonempty (Model V.region (GP.clear F) (point F i x (ball_subset_closedBall hx)) (E 3)) := by
  let _ : IsManifold (𝓡 5) ∞ V.Y := V.smooth
  have hx' := ball_subset_closedBall hx
  obtain ⟨e,hs,he⟩ := straighten (F.smooth i x hx') (F.immersion i x hx')
  have h₀ := he.self_of_nhds
  have hc : Tendsto e (𝓝 (x,0)) (𝓝 (F.disk i x)) := by
    rw [← h₀]
    exact e.continuousAt hs
  have hproj : Tendsto (fun z : E 3 × E 2 => z.1) (𝓝 (x,0)) (𝓝 x) :=
    continuous_fst.continuousAt
  have hP : ∀ᶠ u in 𝓝 x, (u,(0 : E 2)) ∈ e.source ∧ e (u,0) = F.disk i u :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (e.open_source.eventually_mem hs)).and he
  refine ⟨⟨e,x,hs,h₀,univ,convex_univ,?_,?_⟩⟩
  · filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp (F.interior i hx))]
      with p hp
    exact iff_of_true hp (mem_univ _)
  · filter_upwards [hc.eventually (local_disk F hx' hP),e.open_source.eventually_mem hs,
      hproj.eventually he,hproj.eventually (isOpen_ball.eventually_mem hx)]
      with p hp hps hpe hpx
    intro _
    constructor
    · intro h hzero
      have hq : e p = F.disk i p.1 := by
        rw [← hpe,← hzero]
      exact (GP.outside_iff F).mp h i p.1 (ball_subset_closedBall hpx) hq.symm
    · intro h
      by_contra hn
      obtain ⟨u,_,⟨hus,hue⟩,hu⟩ := hp hn
      exact h (congrArg Prod.snd (e.injOn hps hus (hue.trans hu).symm))

theorem interior_flat {i : Fin m} {x : E 3} (hx : x ∈ ball (0 : E 3) 1) :
    Flat (range F.inclusion) (point F i x (ball_subset_closedBall hx)) := by
  rw [range_inclusion]
  exact (interior_model (i := i) F hx).some.flat

end TwoLink.External.Thom
