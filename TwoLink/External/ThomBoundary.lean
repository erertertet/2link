module

public import TwoLink.External.ThomCollar
public import TwoLink.External.ComplementNormal

/-!
# Product charts at the incoming end

Use a sphere chart along the core, the two tube coordinates normal
to it, and inward collar time. In these coordinates the region has the
single inequality t ≥ 0 and its initial slice is t = 0.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Set Topology Metric Filter Ambient

variable {m : ℕ} {L : TwoLink m} {V : Cobordism (Sphere 4)}
    (T : ProductTube L) (F : V.Filling (fromSphere L))

def swap : ((E 2 × ℝ) × E 2) ≃ₜ ((E 2 × E 2) × ℝ) :=
  ((Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _))).trans
    (Homeomorph.prodAssoc _ _ _).symm

include T in
theorem boundary_model (i : Fin m) (x : Sphere 2) :
    ∃ B : Model V.region (GP.clear F)
        (point F i x.val (sphere_subset_closedBall x.property)) (E 2 × ℝ),
      B.a.2 = 0 ∧ B.S = {u | 0 ≤ u.2} ∧
      ∀ p h, (⟨B.e p,h⟩ : V.Space) ∈ range V.incoming.endMap ↔ p.1.2 = 0 := by
  let c := chartAt (E 2) x
  have hx : x ∈ c.source := mem_chart_source _ _
  let p := ((c x,(0 : ℝ)),(0 : E 2))
  let a := swap.toOpenPartialHomeomorph.trans
    ((c.symm.prod (OpenPartialHomeomorph.refl (E 2))).prod (OpenPartialHomeomorph.refl ℝ))
  have ha : p ∈ a.source := ⟨mem_univ _,⟨c.map_source hx,mem_univ _⟩,mem_univ _⟩
  let b := Prod.map (T.tubeMap i) (id : ℝ → ℝ)
  have hb : IsOpenEmbedding b := (T.tubeOpen i).prodMap IsOpenEmbedding.id
  let _ : Nonempty (ProductTube.Tube × ℝ) := ⟨((x,0),0)⟩
  let d := a.trans (hb.toOpenPartialHomeomorph b)
  have hd : p ∈ d.source := ⟨ha,mem_univ _⟩
  have : Nonempty (Sphere 4 × ℝ) := ⟨b ((x,0),0)⟩
  let e := d.trans ((GP.collar_open V.incoming).toOpenPartialHomeomorph V.incoming.c)
  have he : p ∈ e.source := ⟨hd,mem_univ _⟩
  have hcenter : d p = ((fromSphere L).sphere i x,(0 : ℝ)) := by
    change (T.chart ((i,c.symm (c x)),0),(0 : ℝ)) = _
    rw [c.left_inv hx,T.zero]
    rfl
  have hce : e p = F.disk i x := by
    change V.incoming.c (d p) = _
    rw [hcenter,F.boundary]
  have hconv : Convex ℝ {u : E 2 × ℝ | 0 ≤ u.2} :=
    convex_halfSpace_ge (LinearMap.snd ℝ (E 2) ℝ).isLinear 0
  have hoff : ∀ᶠ q in 𝓝 p, 0 ≤ q.1.2 → (e q ∈ GP.clear F ↔ q.2 ≠ 0) := by
    have h := collar_off F i x
    rw [← hcenter] at h
    filter_upwards [(d.continuousAt hd).eventually h] with q hq
    intro hq'
    exact (hq hq').trans (T.off_link (i,c.symm q.1.1) q.2)
  let B : Model V.region (GP.clear F)
      (point F i x.val (sphere_subset_closedBall x.property)) (E 2 × ℝ) :=
    ⟨e,p.1,he,hce,_,hconv,Eventually.of_forall
      (fun q => V.incoming.inside (d q).1 (d q).2),hoff⟩
  exact ⟨B,rfl,rfl,fun q h => incoming_time V (d q) h⟩

include T in
theorem boundary_chart (i : Fin m) (x : Sphere 2) :
    Flat (range F.inclusion) (point F i x.val (sphere_subset_closedBall x.property)) ∧
    Initial (range F.inclusion) (range V.incoming.endMap)
      (point F i x.val (sphere_subset_closedBall x.property)) := by
  obtain ⟨B,ha,hs,he⟩ := boundary_model T F i x
  rw [range_inclusion]
  exact ⟨B.flat,B.end_initial ha hs he⟩

include T in
theorem flat_all (p : V.Space) (hp : p ∉ range F.inclusion) :
    Flat (range F.inclusion) p := by
  rw [range_inclusion,mem_preimage] at hp
  have hm : p.val ∈ ⋃ i, F.disk i '' closedBall (0 : E 3) 1 := not_not.mp hp
  obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hm
  obtain rfl : point F i u hu = p := Subtype.ext he
  rcases (mem_closedBall.mp hu).lt_or_eq with h | h
  · exact interior_flat (i := i) F (mem_ball.mpr h)
  · exact (boundary_chart T F i ⟨u,mem_sphere.mpr h⟩).1

end TwoLink.External.Thom
