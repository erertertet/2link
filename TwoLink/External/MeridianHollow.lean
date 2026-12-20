module

public import TwoLink.External.MeridianGap
public import TwoLink.External.MeridianTraceAtlas
public import TwoLink.External.HollowCollar

/-!
# Puncturing the ambient ball away from the trace

The hole misses the full inverse images of sufficiently small closed
meridian disks. The same product coordinates therefore work up to
and across the outer boundary of the punctured ball.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Metric MeridianAttach

variable {m : ℕ} {L : TwoLink m}

structure Hole (M : Trace L) extends M.Atlas where
  H : Hollow
  free : ∀ z ∈ closedBall H.p H.r, ∀ i, M.f z ∉ disk M.a i '' closedBall 0 radius

theorem hole (M : Trace L) : Nonempty M.Hole := by
  obtain ⟨p,s,r,hp,hs,hs',hr,_,hf⟩ := M.gap
  obtain ⟨A⟩ := M.atlas
  refine ⟨⟨⟨A.T,min r A.radius,lt_min hr A.pos,(min_le_right _ _).trans_lt A.lt_one,
    fun i => (min_le_right _ _).trans_lt (A.fits i),
    fun i z hz v hv => A.full i z hz v (hv.trans (min_le_right _ _))⟩,
    ⟨p,s,hp,hs,hs'⟩,?_⟩⟩
  exact fun z hz i hu => hf z hz i (image_mono (closedBall_subset_closedBall (min_le_left _ _)) hu)

namespace Hole

variable {M : Trace L} (D : M.Hole) {i : Fin m} {z : E 5} {v : E 2}

lemma away (hv : ‖v‖ ≤ D.radius) (he : M.f z = disk M.a i v) : D.H.r < ‖z - D.H.p‖ := by
  by_contra! h
  exact D.free z (mem_closedBall.mpr (by rw [dist_eq_norm]; exact h)) i
    ⟨v,mem_closedBall_zero_iff.mpr hv,he.symm⟩

lemma rim_off (x : Sphere 4) : M.f (D.H.outgoing.c (x,0)) ∉ range (center M.a) := by
  rintro ⟨i,hi⟩
  rw [D.H.outgoing_zero] at hi
  exact (D.away (by simpa using D.pos.le : ‖(0:E 2)‖ ≤ D.radius) hi.symm).ne
    (D.H.inner_dist x).symm

lemma region_iff (hv : ‖v‖ ≤ D.radius) (he : M.f z = disk M.a i v) :
    z ∈ D.H.region ↔ ‖z‖ ≤ 1 := by
  rw [D.H.mem_region,and_iff_left (D.away hv he).le]

lemma interior_iff (hv : ‖v‖ ≤ D.radius) (he : M.f z = disk M.a i v) :
    z ∈ interior D.H.region ↔ ‖z‖ < 1 := by
  rw [D.H.mem_interior,and_iff_left (D.away hv he)]

lemma region_disk (hv : ‖v‖ ≤ D.radius) :
    z ∈ D.H.region ∧ M.f z = disk M.a i v ↔
      ∃ x : (M.P i).Space, ‖x.val‖ ≤ 1 ∧ (D.T i).map (x,v) = z := by
  rw [← D.toAtlas.full_iff (by norm_num) le_rfl hv]
  exact and_congr_left (D.region_iff hv)

lemma interior_disk (hv : ‖v‖ ≤ D.radius) :
    z ∈ interior D.H.region ∧ M.f z = disk M.a i v ↔
      ∃ x : (M.P i).Space, ‖x.val‖ < 1 ∧ (D.T i).map (x,v) = z := by
  rw [← D.toAtlas.full_iff_lt (by norm_num) le_rfl hv]
  exact and_congr_left (D.interior_iff hv)

end Hole
end TwoLink.External.Meridian.Trace
