module

public import TwoLink.External.FibreSection
public import TwoLink.External.FibreMatch

/-!
# Regularity survives a tangential surgery

Off the surgery tube, the original local sections are carried by the
common chart. On the new patch the explicit equatorial section handles
both the overlap and the belt sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet.Lift

open Filter Set Function Manifold Ambient Topology Metric SurgerySpace PlanePair MeridianAttach
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} {A : S.Sheet i B} {P : B.Site}
  (J : A.Lift P) (h : S.Compatible J.D)

abbrev state := J.tangent.surgery h

lemma read_out {x : S.V.Y} (hx : x ∉ range J.D.t.map) (j : Fin m) :
    (J.state h).read j ∘ J.D.t.transfer =ᶠ[𝓝 x] S.read j := by
  have ho : x ∈ (J.D.t.map '' (univ ×ˢ closedBall 0 1))ᶜ := fun ⟨z,_,he⟩ => hx ⟨z,he⟩
  filter_upwards [(J.D.t.closed_cylinder 1).isOpen_compl.mem_nhds ho] with y hy
  have hu : y ∉ J.D.t.inner := fun h' => hy
    (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) h')
  exact congrArg (invFun (disk M.a j)) (J.tangent.changeMap.transfer hu)

lemma read_in (q : Patch 1 1) :
    (J.state h).read i ∘ J.D.t.insert =ᶠ[𝓝 (band q)] beltCoord J.r := by
  have h₀ : beltCoord J.r (band q) ∈ ball (0:E 2) 1 :=
    by rw [belt_coord_zero]; exact mem_ball_self zero_lt_one
  filter_upwards [(belt_smooth_coord J.r (band q)).continuousAt
    (isOpen_ball.mem_nhds h₀)] with z hz
  apply (J.state h).read_eq (mem_ball_zero_iff.mp hz)
  refine (J.tangent.changeMap.insert z).trans ?_
  change disk M.a i (squeeze J.r (PlanePair.normal (beltRadius z.2 • z.1.val))) = _
  rw [map_smul]
  rfl

lemma regular_in (q : Patch 1 1) :
    NormalShift.Regular ((J.state h).read i) (J.D.t.insert (band q)) := by
  obtain ⟨s,h₀,hs,hi⟩ := belt_section J.pos q
  exact NormalShift.regular_chart (J.D.t.insert_local J.D.smooth J.D.dim _)
    (J.read_in h q) (Eventually.of_forall (belt_smooth_coord J.r)) s h₀ hs hi

lemma regular_out (hr : S.Regular) {j : Fin m} {x : S.V.Y} (hx : x ∉ range J.D.t.map)
    (hy : x ∈ S.V.region ∩ S.fibre j) :
    NormalShift.Regular ((J.state h).read j) (J.D.t.transfer x) := by
  have ho : x ∈ J.D.t.old := fun ⟨u,hu⟩ => hx ⟨(u,0),hu⟩
  obtain ⟨s,h₀,hs,hi⟩ := (hr j _ hy).section_at
  exact NormalShift.regular_chart (J.D.t.transfer_local J.D.smooth J.D.dim ho)
    (J.read_out h hx j) (hr j _ hy).smooth s h₀ hs hi

lemma insert_iff (j : Fin m) (z : Patch 3 1) :
    J.D.t.insert z ∈ (J.state h).fibre j ↔ j = i ∧ z ∈ range band := by
  rw [J.tangent.insert_iff h j z]
  exact and_congr_right fun _ => band_range z

theorem regular (hr : S.Regular) : (J.state h).Regular := by
  intro j z hz
  by_cases ht : z ∈ range J.D.t.insert
  · obtain ⟨y,rfl⟩ := ht
    obtain ⟨rfl,q,rfl⟩ := (J.insert_iff h j y).mp hz.2
    exact J.regular_in h q
  obtain ⟨x,rfl⟩ := (J.D.t.cover z).resolve_right ht
  have hu : x.val ∉ range J.D.t.map := by
    rintro ⟨q,hq⟩
    have hn := J.D.t.map_mem_old.mp (hq.symm ▸ x.property : J.D.t.map q ∈ J.D.t.old)
    exact ht ⟨_,(J.D.t.keep_eq_insert.mpr
      ⟨flip_nonzero hn,by rwa [flip_flip hn,eq_comm]⟩).symm⟩
  have hm : x.val ∈ S.V.region := by
    change x ∈ Subtype.val ⁻¹' S.V.region
    rw [← J.D.t.keep_preimage J.D.inside]
    exact hz.1
  rw [← J.D.t.transfer_val x]
  exact J.regular_out h hr hu ⟨hm,(J.tangent.keep_iff h j x).mp hz.2⟩

end TwoLink.External.Meridian.Trace.State.Sheet.Lift
