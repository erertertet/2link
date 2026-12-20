module

public import TwoLink.External.MeridianTrace

/-!
# A ball missing all the regular fibres and a uniform normal neighborhood

A submersion cannot vanish on an open set. Choose an interior point
away from the fibres and then shrink the target discs and the ball
around the point. The resulting closed ball misses the entire inverse
image of the smaller closed discs.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Metric Topology Filter Function MeridianAttach
open scoped Topology

variable {m : ℕ} {L : TwoLink m} (M : Trace L)

lemma free_point {x : E 5} {U : Set (E 5)} (hu : U ∈ 𝓝 x) :
    ∃ p ∈ U, M.f p ∉ range (center M.a) := by
  by_contra! h
  obtain ⟨i,hi⟩ := h x (mem_of_mem_nhds hu)
  have hx := (M.fibre i x).mpr hi.symm
  have he : (M.P i).g =ᶠ[𝓝 x] fun _ => (0:E 2) := by
    filter_upwards [hu,(M.P i).opened.mem_nhds hx.1] with y hy hy'
    obtain ⟨j,hj⟩ := h y hy
    exact (disk_unique M.a (M.small i y hy') ((M.value i y hy').symm.trans hj.symm)).2
  have hr := (M.P i).regular x hx.1 hx.2
  rw [he.fderiv_eq,fderiv_const_apply] at hr
  obtain ⟨v,hv⟩ := exists_ne (0 : E 2)
  obtain ⟨w,hw⟩ := hr v
  exact hv hw.symm

lemma free_radius {p : E 5} (hp : M.f p ∉ range (center M.a)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, M.f p ∉ disk M.a i '' closedBall 0 r := by
  rcases cover M.a (M.f p) with ⟨b,hb⟩|⟨i,v,hv⟩
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    rintro j ⟨w,hw,he⟩
    exact disk_ne_base _ _ ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)) b
      (he.trans hb.symm)
  have hne : v.val ≠ 0 := fun h => hp ⟨i,(congrArg (disk M.a i) h.symm).trans hv⟩
  have hlt : ‖v.val‖ < 1 := mem_ball_zero_iff.mp v.property
  have hpos := norm_pos_iff.mpr hne
  refine ⟨‖v.val‖ / 2,half_pos hpos,(half_lt_self hpos).trans hlt,?_⟩
  rintro j ⟨w,hw,he⟩
  have eq := (disk_unique M.a hlt (hv.trans he.symm)).2
  exact (half_lt_self hpos).not_ge (by simpa only [eq] using mem_closedBall_zero_iff.mp hw)

theorem gap :
    ∃ (p : E 5) (s r : ℝ), ‖p‖ < 1/4 ∧ 0 < s ∧ s < 1/4 ∧ 0 < r ∧ r < 1 ∧
      ∀ z ∈ closedBall p s, ∀ i, M.f z ∉ disk M.a i '' closedBall 0 r := by
  obtain ⟨p,hp,h⟩ := M.free_point (ball_mem_nhds (0:E 5) (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨r,hr,hr',hfree⟩ := M.free_radius h
  have hn : ∀ᶠ z in 𝓝 p, ∀ i, M.f z ∉ disk M.a i '' closedBall 0 r := by
    apply eventually_all.mpr
    intro i
    exact M.f.continuous.continuousAt.eventually
      ((disk_closed M.a i hr').isOpen_compl.eventually_mem (hfree i))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (show {z | ∀ i, M.f z ∉ disk M.a i ''
    closedBall 0 r} ∈ 𝓝 p from hn)
  refine ⟨p,min (s/2) (1/8),r,mem_ball_zero_iff.mp hp,lt_min (half_pos hs) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),hr,hr',fun z hz => ?_⟩
  exact hsub (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hs)) hz)

end TwoLink.External.Meridian.Trace
