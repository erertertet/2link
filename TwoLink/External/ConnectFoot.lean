module

public import TwoLink.External.ConnectRoute

/-!
# Two separated coordinate charts for the ends of a joining arc

Fix the same small linear coordinates on the normal two-disks.
In these coordinates the two short normal segments have matching
values in the attached disk, including their common outer value.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology ContDiff
open Set Function Filter Metric MeridianAttach

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}

abbrev PlaneFrame := (ℝ × ℝ) ≃L[ℝ] E 2

theorem small_planeFrame {r : ℝ} (hr : 0 < r) :
    ∃ J : PlaneFrame, ∀ t : ℝ, |t| ≤ 2 → ‖J (t,0)‖ < r := by
  let e : PlaneFrame := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,E])
  have h : ContinuousAt (fun t : ℝ => e (t,0)) 0 := by fun_prop
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp h r hr
  let a : ℝˣ := Units.mk0 (δ / 3) (by positivity)
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.smulOfUnit a).toContinuousLinearEquiv
  refine ⟨A.trans e,fun t ht => ?_⟩
  have ht' : dist (δ/3*t) 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < δ/3)]
    nlinarith
  have he := hb ht'
  change ‖e ((δ / 3) • (t,(0 : ℝ)))‖ < r
  rw [show e ((0 : ℝ),0) = 0 from map_zero _,dist_zero_right] at he
  simpa [Prod.smul_mk,smul_eq_mul] using he

def endMap (x : (M.P i).Space) (v : E 2) (u : E 3) : E 5 :=
  let c := (M.P i).coordinates x
  c.e.symm (v,u + (c.e x.val).2)

def endDomain (x : (M.P i).Space) (v : E 2) (u : E 3) : Prop :=
  let c := (M.P i).coordinates x
  (v,u + (c.e x.val).2) ∈ c.e.target

theorem end_zero (x : (M.P i).Space) : endDomain x 0 0 ∧ endMap x 0 0 = x.val := by
  let c := (M.P i).coordinates x
  have he : ((0 : E 2),(0 : E 3) + (c.e x.val).2) = c.e x.val := by
    rw [zero_add]
    exact (c.slice x).symm
  change _ ∈ c.e.target ∧ c.e.symm _ = x.val
  rw [he]
  exact ⟨c.e.map_source c.center,c.e.left_inv c.center⟩

theorem end_small (x : (M.P i).Space) {U : Set (E 5)} (hu : U ∈ 𝓝 x.val) :
    ∀ᶠ v in 𝓝 (0 : E 2), endDomain x v 0 ∧ endMap x v 0 ∈ U := by
  let c := (M.P i).coordinates x
  have hn : ContinuousAt (fun v : E 2 => (v,(0 : E 3) + (c.e x.val).2)) 0 := by fun_prop
  have hd := (end_zero x).1
  exact (hn.eventually (c.e.open_target.eventually_mem hd)).and
    (((c.e.symm.continuousAt hd).tendsto.comp hn.tendsto).eventually
      (show ∀ᶠ z in 𝓝 (endMap x 0 0), z ∈ U by rw [(end_zero x).2];exact hu))

variable {x : (M.P i).Space} {v : E 2} {u : E 3}

theorem end_proj (h : endDomain x v u) :
    endMap x v u ∈ (M.P i).U ∧ (M.P i).g (endMap x v u) = v := by
  let c := (M.P i).coordinates x
  exact ⟨c.inside (c.e.map_target h),
    (c.first _).symm.trans (congrArg Prod.fst (c.e.right_inv h))⟩

lemma end_value (h : endDomain x v u) : M.f (endMap x v u) = disk M.a i v := by
  rw [M.value _ _ (end_proj h).1,(end_proj h).2]

lemma end_off (h : endDomain x v u) (hv : v ≠ 0) :
    endMap x v u ∈ (⋃ j, (M.P j).locus)ᶜ := by
  rw [M.exterior_iff,end_value h]
  exact disk_off M.a i hv


structure Ends (M : Trace L) (i : Fin m) where
  x : (M.P i).Space
  y : (M.P i).Space
  apart : ¬Joined x y
  J : PlaneFrame
  left : ∀ t : ℝ, |t| ≤ 2 → endDomain x (J (t,0)) 0 ∧ ‖endMap x (J (t,0)) 0‖ < 7/8
  right : ∀ t : ℝ, |t| ≤ 2 → endDomain y (J (t,0)) 0 ∧ ‖endMap y (J (t,0)) 0‖ < 7/8
  sep : ∀ s t : ℝ, |s| ≤ 2 → |t| ≤ 2 → endMap x (J (s,0)) 0 ≠ endMap y (J (t,0)) 0

theorem ends (M : Trace L) (i : Fin m) (h : ¬PathConnectedSpace (M.part i)) :
    Nonempty (M.Ends i) := by
  obtain ⟨x,y,hx,hy,hn⟩ := M.split_points i h
  have he : x.val ≠ y.val := fun H => hn ((Subtype.ext H : x = y) ▸ Joined.refl x)
  obtain ⟨U,V,hu,hv,hU,hV,hd⟩ := t2_separation he
  have hx' : U ∩ ball 0 (7/8) ∈ 𝓝 x.val := inter_mem (hu.mem_nhds hU)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  have hy' : V ∩ ball 0 (7/8) ∈ 𝓝 y.val := inter_mem (hv.mem_nhds hV)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    ((end_small x hx').and (end_small y hy'))
  obtain ⟨J,hJ⟩ := small_planeFrame hr
  have hj (t : ℝ) (ht : |t| ≤ 2) := hb (y := J (t,0)) (by rw [dist_zero_right];exact hJ t ht)
  exact ⟨⟨x,y,hn,J,fun t ht => ⟨(hj t ht).1.1,mem_ball_zero_iff.mp (hj t ht).1.2.2⟩,
    fun t ht => ⟨(hj t ht).2.1,mem_ball_zero_iff.mp (hj t ht).2.2.2⟩,
    fun s t hs ht hst => disjoint_left.mp hd (hst ▸ (hj s hs).1.2.1) (hj t ht).2.2.1⟩⟩

namespace Ends

variable (A : M.Ends i)

lemma nonzero {t : ℝ} (ht : t ≠ 0) : A.J (t,0) ≠ 0 := by
  rw [ne_eq,map_eq_zero_iff _ A.J.injective]
  exact fun h => ht (congrArg Prod.fst h)

def start : M.Exterior :=
  ⟨_,end_off (A.left (3/4) (by norm_num)).1 (A.nonzero (by norm_num))⟩

def finish : M.Exterior :=
  ⟨_,end_off (A.right (3/4) (by norm_num)).1 (A.nonzero (by norm_num))⟩

def common : Off M.a := liftDisk M.a i ⟨A.J (3/4,0),A.nonzero (by norm_num)⟩

theorem route (h : M.Marked) :
    ∃ p : Path A.start A.finish, (∀ t, ‖(p t).val‖ ≤ 7/8) ∧ Connect.Null M.mapOff p A.common :=
  h.route (r := 7/8) (x := A.start) (y := A.finish) (w := A.common) (by norm_num)
    (A.left (3/4) (by norm_num)).2.le (A.right (3/4) (by norm_num)).2.le
    (Subtype.ext (end_value (A.left (3/4) (by norm_num)).1))
    (Subtype.ext (end_value (A.right (3/4) (by norm_num)).1))

end Ends
end TwoLink.External.Meridian.Trace
