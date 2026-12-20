module

public import TwoLink.External.PunctureDepth
public import TwoLink.External.PunctureWidth
public import TwoLink.External.PunctureTrim

/-!
# A parametrized common ball

Angular coordinates and affine depth give an explicit chart and a
smooth inverse along its image. On the prescribed latitudes it agrees
exactly with the original fillings at the rescaled radii.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric Polar

variable {m : ℕ} {L : TwoLink m} {D : SliceDisks L}

structure ChartData (D : SliceDisks L) where
  P : Projection D
  W : Width m
  R : P.Radius
  B : P.Background R W.Q

theorem exists_chartData (D : SliceDisks L) (hm : 2 ≤ m) : Nonempty (ChartData D) := by
  obtain ⟨P⟩ := exists_projection D hm
  obtain ⟨W⟩ := exists_width m
  obtain ⟨R⟩ := P.radius
  obtain ⟨B⟩ := P.background R W.Q
  exact ⟨⟨P,W,R,B⟩⟩

namespace ChartData

variable (C : ChartData D)

def coord (x : E 5) := C.W.coord C.R.r (frame.symm x).1

def depth (x : E 5) := C.B.value (C.coord x) (frame.symm x).2

def chart (x : E 5) := C.P.point (C.P.ray (C.coord x)) (C.depth x)

def unpack (y : E 5) : Base := (stack 3).symm (C.P.G.map.symm (C.P.angle y))

def inverse (y : E 5) : E 5 :=
  frame (C.W.undo C.R.r (C.unpack y),
    (C.P.h (y - C.P.p) - C.B.baseDepth (C.unpack y)) / C.B.δ)

lemma le_one : C.R.r ≤ 1 := by linarith [C.R.bound]

lemma box {x : E 5} (hx : x ∈ ball (0 : E 5) 1) :
    C.coord x ∈ Projection.region C.W.Q ∧ ‖(C.coord x).1‖ ≤ C.R.r ∧
      |(frame.symm x).2| ≤ 1 := by
  have h : ‖frame (frame.symm x)‖ ≤ 1 := by
    simpa [mem_ball] using (mem_ball.mp hx).le
  exact ⟨C.W.coord_region C.R.pos C.le_one h,C.W.coord_bound C.R.pos h,(frame_bound h).2.2⟩

lemma good {x : E 5} (hx : x ∈ ball (0 : E 5) 1) :
    0 < C.depth x ∧ C.chart x ∈ ball 0 1 := by
  obtain ⟨hu,hr,ht⟩ := C.box hx
  exact C.B.good hu hr ht

lemma unpack_chart {x : E 5} (hx : x ∈ ball (0 : E 5) 1) :
    C.unpack (C.chart x) = C.coord x := by
  unfold unpack chart
  rw [C.P.angle_point _ (C.good hx).1.ne',Projection.ray,
    C.P.G.map.symm_apply_apply,(stack 3).symm_apply_apply]

lemma left {x : E 5} (hx : x ∈ ball (0 : E 5) 1) : C.inverse (C.chart x) = x := by
  rw [inverse,C.unpack_chart hx,chart,C.P.height_point,depth,Projection.Background.value,
    add_sub_cancel_left,mul_div_cancel_left₀ _ C.B.pos.ne']
  unfold coord
  rw [C.W.left C.R.pos,Prod.mk.eta,frame.apply_symm_apply]

lemma coord_smooth : ContDiff ℝ ∞ C.coord :=
  (C.W.coord_smooth C.R.r).comp frame.symm.contDiff.fst

lemma depth_smooth {x : E 5} (hx : x ∈ ball (0 : E 5) 1) : ContDiffAt ℝ ∞ C.depth x :=
  ((C.B.smooth (C.box hx).1.1).comp x C.coord_smooth.contDiffAt).add
    (contDiffAt_const.mul frame.symm.contDiff.snd.contDiffAt)

lemma chart_smooth {x : E 5} (hx : x ∈ ball (0 : E 5) 1) : ContDiffAt ℝ ∞ C.chart x := by
  have h := C.P.ray_smooth.comp C.coord_smooth
  exact contDiffAt_const.add ((C.depth_smooth hx).smul
    (C.P.J.contDiff.contDiffAt.comp x (h.contDiffAt.prodMk contDiffAt_const)))

lemma inverse_smooth {x : E 5} (hx : x ∈ ball (0 : E 5) 1) :
    ContDiffAt ℝ ∞ C.inverse (C.chart x) := by
  have hn : C.P.h (C.chart x - C.P.p) ≠ 0 := by
    rw [chart,C.P.height_point]
    exact (C.good hx).1.ne'
  have hu : ContDiffAt ℝ ∞ C.unpack (C.chart x) :=
    (stack 3).symm.contDiff.contDiffAt.comp _
      (C.P.G.inverse.contDiffAt.comp _ (C.P.angle_smooth hn))
  have hd : ContDiffAt ℝ ∞ C.B.baseDepth (C.unpack (C.chart x)) := by
    rw [C.unpack_chart hx]
    exact C.B.smooth (C.box hx).1.1
  have hf : ContDiffAt ℝ ∞ (fun y => C.P.h (y - C.P.p)) (C.chart x) :=
    C.P.h.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  exact frame.contDiff.contDiffAt.comp _
    (((C.W.undo_smooth C.R.r).contDiffAt.comp _ hu).prodMk
      ((hf.sub (hd.comp _ hu)).div_const C.B.δ))

lemma immersion {x : E 5} (hx : x ∈ ball (0 : E 5) 1) :
    Injective (fderiv ℝ C.chart x) := by
  have he : C.inverse ∘ C.chart =ᶠ[𝓝 x] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ h => C.left h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((C.inverse_smooth hx).differentiableAt (by simp))
    ((C.chart_smooth hx).differentiableAt (by simp)),fderiv_id] at hd
  intro v w hv
  have h := congrArg (fderiv ℝ C.inverse (C.chart x)) hv
  change ((fderiv ℝ C.inverse (C.chart x)).comp (fderiv ℝ C.chart x)) v =
    ((fderiv ℝ C.inverse (C.chart x)).comp (fderiv ℝ C.chart x)) w at h
  rw [hd] at h
  exact h

lemma inj : InjOn C.chart (ball 0 1) := by
  intro x hx y hy h
  exact (C.left hx).symm.trans ((congrArg C.inverse h).trans (C.left hy))


lemma avoids (i : Fin m) (x : E 3) (hx : C.R.r * scale i * (midpoint : ℝ) < ‖x‖)
    (hx' : x ∈ sourceBall) :
    D.disk i x ∉ C.chart '' closedBall (0 : E 5) (midpoint : ℝ) := by
  rintro ⟨y,hy,he⟩
  have hy' := closedBall_subset_ball (show (midpoint : ℝ) < 1 from midpoint_lt_one) hy
  obtain ⟨hu,hr,ht⟩ := C.box hy'
  obtain ⟨hz,hq⟩ := C.B.hit hu hr ht hx' he
  have hf : ‖frame (frame.symm y)‖ ≤ (midpoint : ℝ) := by
    simpa [mem_closedBall] using hy
  rw [hz] at hx
  exact hx.not_ge (C.W.cut_bound i C.R.pos hf hq)

lemma middle {x : E 5} (hx : x ∈ ball (0 : E 5) 1) (ht : (frame.symm x).2 = 0)
    {i : Fin m} {z : E 3} (hu : C.coord x = (z,slope i)) : C.chart x = D.disk i z := by
  obtain ⟨h,hz,_⟩ := C.box hx
  rw [hu] at h hz
  have hpatch := C.R.patch i (z,slope i) 0 hz (by simpa using C.R.pos)
    (by simpa using C.R.pos.le)
  have hdir : C.P.ray (z,slope i) = C.P.dir i z := hpatch.1
  rw [chart,depth,hu,ht,C.B.middle,hdir]
  exact C.P.reconstruct i h.1

lemma collar : ∀ᶠ r : ℝ in 𝓝 (midpoint : ℝ), ∀ i (x : Sphere 2),
    C.chart (r • ((unlink m).component i x).val) =
      D.disk i ((C.R.r * scale i) • (r • x.val)) := by
  have h : (1:ℝ)/3 < midpoint := by change (1:ℝ)/3 < 1/2; norm_num
  filter_upwards [Ioo_mem_nhds h (show (midpoint : ℝ) < 1 from midpoint_lt_one)]
    with r hr i x
  change C.chart (r • frame (latitude i x)) = _
  have he : frame.symm (r • frame (latitude i x)) = r • latitude i x := by
    rw [map_smul,frame.symm_apply_apply]
  refine C.middle ?_ ?_ ?_
  · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < r by linarith [hr.1]),latitude_norm,mul_one]
    exact hr.2
  · rw [he]
    exact mul_zero r
  · rw [coord,he]
    exact C.W.coord_latitude _ _ _ hr.1.le

def smallBall : SmallBall D C.R.r where
  chart := C.chart
  smooth := fun _ hx => (C.chart_smooth hx).contDiffWithinAt
  immersion := fun _ hx => C.immersion hx
  inj := C.inj
  inside := fun _ hx => (C.good hx).2
  avoids := C.avoids
  collar := C.collar

include C in
theorem round : Nonempty (Round L (unlink m)) :=
  C.smallBall.round C.R.pos C.le_one

end ChartData

end TwoLink.External.Puncture

namespace TwoLink.External

/-- For each component count the same ordered, parametrized unlink can
be used to puncture every collared filling. -/
theorem roundPosition : Polar.RoundPosition := by
  intro m hm
  refine ⟨Puncture.unlink m,fun L D => ?_⟩
  obtain ⟨C⟩ := Puncture.exists_chartData D hm
  exact C.round

/-- Puncturing at the common unlink and gluing the resulting cylinders
yields a smooth concordance with exactly the prescribed endpoints. -/
theorem punctureAndGlue : PunctureAndGlue :=
  Polar.punctureAndGlue_of_round roundPosition

end TwoLink.External

namespace TwoLink

/-- Any two slice links with the same number of components are smoothly
concordant with both boundary parametrizations fixed. -/
theorem concordant_of_slice {m : ℕ} (hm : 2 ≤ m) {L K : TwoLink m}
    (hL : SmoothlySlice L) (hK : SmoothlySlice K) : Concordant L K :=
  External.punctureAndGlue m hm L K hL hK

end TwoLink
