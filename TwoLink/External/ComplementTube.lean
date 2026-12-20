module

public import TwoLink.External.ComplementFinite

/-!
# A compact exterior from a product tubular neighborhood

The normal coordinate in each open tube ranges over the whole plane.
At time t, a vector of radius r is moved along its ray to radius max(t,r).
The map is constant outside the tube of radius one, so the homotopy
extends over the complement without any boundary regularity for the chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped unitInterval Topology

variable {m : ℕ}

/-- One simultaneous product tubular neighborhood. The source condition
imposes no bound on the radius in these coordinates. -/
structure ProductTube (L : TwoLink m) where
  chart : OpenPartialHomeomorph ((Fin m × Sphere 2) × E 2) (Sphere 4)
  source : chart.source = Set.univ
  zero : ∀ i x, chart ((i,x),0) = L.component i x

namespace ProductTube

variable {L : TwoLink m} (T : ProductTube L)

theorem inj : Function.Injective T.chart := by
  have h := T.chart.injOn
  rwa [T.source,Set.injOn_univ] at h

theorem cont : Continuous T.chart := by
  have h := T.chart.continuousOn
  rwa [T.source,continuousOn_univ] at h

theorem off_link (b : Fin m × Sphere 2) (z : E 2) : T.chart (b,z) ∈ L.carrierᶜ ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (Set.mem_iUnion.mpr ⟨b.1, b.2, (T.zero b.1 b.2).symm⟩)
  · intro h hz
    obtain ⟨i,x,hx⟩ := Set.mem_iUnion.mp hz
    exact h (congrArg Prod.snd (T.inj (hx.symm.trans (T.zero i x).symm)))

theorem ne_zero (x : L.Complement) (hx : x.val ∈ T.chart.target) :
    (T.chart.symm x.val).2 ≠ 0 := by
  apply (T.off_link _ _).mp
  rw [Prod.mk.eta, T.chart.right_inv hx]
  exact x.property

def inner : Set (Sphere 4) :=
  T.chart '' (Set.univ ×ˢ Metric.ball (0 : E 2) 1)

theorem inner_open : IsOpen T.inner :=
  T.chart.isOpen_image_of_subset_source (isOpen_univ.prod Metric.isOpen_ball)
    (by rw [T.source]; exact Set.subset_univ _)

theorem in_inner (x : Sphere 4) (hx : x ∈ T.chart.target) :
    x ∈ T.inner ↔ ‖(T.chart.symm x).2‖ < 1 := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [T.chart.left_inv (by rw [T.source]; trivial)]
    simpa only [Metric.mem_ball,dist_zero_right] using hp.2
  · intro h
    exact ⟨T.chart.symm x, ⟨Set.mem_univ _, by
      simpa only [Metric.mem_ball,dist_zero_right] using h⟩, T.chart.right_inv hx⟩

theorem compact : IsCompact ((Subtype.val : L.Complement → Sphere 4) ⁻¹' T.innerᶜ) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_preimage_eq_iff.mpr]
  · exact T.inner_open.isClosed_compl.isCompact
  · intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    intro h
    obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp h
    exact hx ⟨((i,y),0), ⟨Set.mem_univ _, Metric.mem_ball_self zero_lt_one⟩, T.zero i y⟩

def expand (t : I) (z : E 2) : E 2 := (max (t : ℝ) ‖z‖ / ‖z‖) • z

theorem norm_expand (t : I) {z : E 2} (hz : z ≠ 0) :
    ‖expand t z‖ = max (t : ℝ) ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  rw [expand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']

theorem expand_eq (t : I) {z : E 2} (hz : z ≠ 0) (h : (t : ℝ) ≤ ‖z‖) :
    expand t z = z := by
  rw [expand,max_eq_right h,div_self (norm_ne_zero_iff.mpr hz),one_smul]

open Classical in
def push (t : I) (x : L.Complement) : Sphere 4 :=
  if x.val ∈ T.chart.target then
    T.chart ((T.chart.symm x.val).1,expand t (T.chart.symm x.val).2)
  else x.val

theorem push_fixed (t : I) (x : L.Complement) (h : x.val ∉ T.inner) :
    T.push t x = x.val := by
  rw [push]
  split
  next hx =>
    rw [expand_eq t (T.ne_zero x hx)
      (t.property.2.trans (not_lt.mp (mt (T.in_inner _ hx).mpr h))),
      Prod.mk.eta,T.chart.right_inv hx]
  exact rfl

theorem push_off (t : I) (x : L.Complement) : T.push t x ∈ L.carrierᶜ := by
  rw [push]
  split
  next hx =>
    apply (T.off_link _ _).mpr
    apply norm_pos_iff.mp
    rw [norm_expand t (T.ne_zero x hx)]
    exact lt_of_lt_of_le (norm_pos_iff.mpr (T.ne_zero x hx)) (le_max_right _ _)
  exact x.property

theorem push_out (x : L.Complement) : T.push 1 x ∉ T.inner := by
  rw [push]
  split
  next hx =>
    rintro ⟨p,hp,he⟩
    have h : ‖p.2‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hp.2
    rw [T.inj he] at h
    exact not_lt.mpr (le_max_left (1:ℝ) ‖(T.chart.symm x.val).2‖)
      ((norm_expand 1 (T.ne_zero x hx)) ▸ h)
  next hx =>
    rintro ⟨p,_,he⟩
    exact hx (he ▸ T.chart.map_source (show p ∈ T.chart.source by rw [T.source]; trivial))

theorem push_zero (x : L.Complement) : T.push 0 x = x.val := by
  rw [push]
  split
  next hx =>
    rw [expand_eq 0 (T.ne_zero x hx) (norm_nonneg _),Prod.mk.eta,T.chart.right_inv hx]
  exact rfl

theorem push_cont : Continuous (fun p : I × L.Complement => T.push p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : ContinuousAt (fun q : I × L.Complement => q.2.val) p :=
    continuous_snd.subtypeVal.continuousAt
  by_cases hx : p.2.val ∈ T.chart.target
  · have hg := (T.chart.continuousAt_symm hx).comp (x := p) hc
    have ht : ContinuousAt (fun q : I × L.Complement => (q.1 : ℝ)) p :=
      continuous_fst.subtypeVal.continuousAt
    have hu := ((ht.sup hg.snd.norm).div hg.snd.norm
      (norm_ne_zero_iff.mpr (T.ne_zero p.2 hx))).smul hg.snd
    apply (T.cont.continuousAt.comp (hg.fst.prodMk hu)).congr_of_eventuallyEq
    filter_upwards [hc.eventually_mem (T.chart.open_target.mem_nhds hx)] with q hq
    exact ite_eq_left hq
  · let C := T.chart '' (Set.univ ×ˢ Metric.closedBall (0 : E 2) 1)
    have hC : IsClosed C :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image T.cont).isClosed
    have hp : p.2.val ∈ Cᶜ := by
      rintro ⟨y,_,hy⟩
      exact hx (hy ▸ T.chart.map_source (show y ∈ T.chart.source by rw [T.source]; trivial))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hc.eventually_mem (hC.isOpen_compl.mem_nhds hp)] with q hq
    exact T.push_fixed q.1 q.2 fun h => hq
      (Set.image_mono (Set.prod_mono (Set.Subset.refl _) Metric.ball_subset_closedBall) h)

def deform (p : I × L.Complement) : L.Complement :=
  ⟨T.push p.1 p.2, T.push_off _ _⟩

theorem deform_cont : Continuous T.deform := T.push_cont.subtype_mk _

include T in
theorem compactCore (x : L.Complement) : HasCompactCore L.Complement := by
  let g : C(L.Complement,L.Complement) := ⟨fun y => T.deform (1,y),
    T.deform_cont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨_,g x,g,T.compact, Set.range_subset_iff.mpr T.push_out, ⟨{
    toFun := T.deform
    continuous_toFun := T.deform_cont
    map_zero_left := fun y => Subtype.ext (T.push_zero y)
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩⟩
  rintro t y hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  exact Subtype.ext (T.push_fixed t (g x) (T.push_out x))

end ProductTube

end TwoLink.External
