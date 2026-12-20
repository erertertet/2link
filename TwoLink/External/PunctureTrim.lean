module

public import TwoLink.External.PunctureLatitude
public import TwoLink.External.PunctureView

/-!
# Reparametrizing each filling near its center

Independent source diffeomorphisms move the cut on each disk to any
smaller radius. They preserve the prescribed boundary and the radial
collar there. This way the common inner ball can be constructed using
only the germs of the disks at their centers.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric Polar

variable {m : ℕ} {L : TwoLink m} {D : SliceDisks L}

lemma preserves_ball (A : AmbientMotion 3) : MapsTo A.map (ball 0 1) (ball 0 1) := by
  obtain ⟨a,ha,hf⟩ := A.fixed
  intro x hx
  rw [mem_ball,dist_zero_right]
  by_contra! h
  have eq := A.map.injective (hf _ (ha.le.trans h))
  rw [eq] at h
  exact h.not_gt (by simpa [mem_ball] using hx)

lemma preserves_closed (A : AmbientMotion 3) : MapsTo A.map sourceBall sourceBall := by
  intro x hx
  rcases (mem_closedBall.mp hx).lt_or_eq with h | h
  · exact ball_subset_closedBall (preserves_ball A (mem_ball.mpr h))
  · obtain ⟨a,ha,hf⟩ := A.fixed
    rw [dist_zero_right] at h
    rwa [hf x (ha.le.trans_eq h.symm)]

def reparam (D : SliceDisks L) (A : Fin m → AmbientMotion 3) : SliceDisks L where
  disk i := D.disk i ∘ (A i).map
  smooth i x hx := (D.smooth i _ (preserves_closed (A i) hx)).comp x
    (A i).smooth.contDiffAt
  immersion i x hx := by
    let F : Motion 3 := ⟨(A i).map,(A i).smooth,(A i).inverse⟩
    have hs := (D.smooth i _ (preserves_closed (A i) hx)).differentiableAt (by simp)
    rw [fderiv_comp x hs ((A i).smooth.differentiable (by simp) _)]
    exact (D.immersion i _ (preserves_closed (A i) hx)).comp (F.derivative _)
  inj i := (D.inj i).comp (A i).map.injective.injOn (preserves_closed (A i))
  inside i := (D.inside i).comp (preserves_ball (A i))
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (D.disjoint hij) ⟨_,preserves_closed (A i) hx,rfl⟩
      ⟨_,preserves_closed (A j) hy,he⟩
  collar := by
    obtain ⟨b,hb,hb',hd⟩ := D.collar
    have hf : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ i x, a ≤ ‖x‖ → (A i).map x = x := by
      rw [eventually_all]
      intro i
      obtain ⟨u,hu,hfix⟩ := (A i).fixed
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu)] with a ha x hx
      exact hfix x (ha.le.trans hx)
    have hh : ∀ᶠ a in 𝓝[<] (1 : ℝ), b < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb')
    have hk : ∀ᶠ a in 𝓝[<] (1 : ℝ), a < 1 := self_mem_nhdsWithin
    obtain ⟨a,ha,ha',hfix⟩ := (hh.and (hk.and hf)).exists
    refine ⟨a,hb.trans ha,ha',?_⟩
    intro i x r hr
    rw [comp_apply,hfix i _ (by simpa [norm_smul,abs_of_pos ((hb.trans ha).trans_le hr.1)]
      using hr.1)]
    exact hd i x r ⟨ha.le.trans hr.1,hr.2⟩

lemma shrink_source {c : ℝ} (hp : 0 < c) (hc : c ≤ 1) :
    ∃ A : AmbientMotion 3, ∀ x, ‖x‖ ≤ 3/4 → A.map x = c • x := by
  have h := Disk.shrink (f := id (α := E 3)) (a := 3/4) (R := 1)
    (by norm_num) (by norm_num) contDiffOn_id (injOn_id _) (fun x _ => by
      rw [fderiv_id]; exact injective_id) (fun _ h => h) hp hc
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun x hx => ?_⟩
  exact (eventually_principal.mp hA) x (by simpa [mem_closedBall] using hx)

lemma shrink_outer {A : AmbientMotion 3} {c : ℝ} (hp : 0 < c)
    (h : ∀ x, ‖x‖ ≤ 3/4 → A.map x = c • x) {x : E 3} (hx : (midpoint : ℝ) < ‖x‖) :
    c * (midpoint : ℝ) < ‖A.map x‖ := by
  by_contra! hn
  have hy : ‖c⁻¹ • A.map x‖ ≤ (midpoint : ℝ) := by
    rwa [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
  have he := h _ (hy.trans (show (midpoint : ℝ) ≤ 3/4 by change (1:ℝ)/2 ≤ 3/4; norm_num))
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [A.map.injective he] at hy
  exact hx.not_ge hy


/-- Input before the disk reparametrizations and correction of orientation.
The radial identity uses different scale factors on the different disks. -/
structure SmallBall (D : SliceDisks L) (ε : ℝ) where
  chart : E 5 → E 5
  smooth : ContDiffOn ℝ ∞ chart (ball 0 1)
  immersion : ∀ x ∈ ball (0 : E 5) 1, Injective (fderiv ℝ chart x)
  inj : InjOn chart (ball 0 1)
  inside : MapsTo chart (ball 0 1) (ball 0 1)
  avoids : ∀ i x, ε * scale i * (midpoint : ℝ) < ‖x‖ → x ∈ sourceBall →
    D.disk i x ∉ chart '' closedBall (0 : E 5) (midpoint : ℝ)
  collar : ∀ᶠ r : ℝ in 𝓝 (midpoint : ℝ), ∀ i (x : Sphere 2),
    chart (r • ((unlink m).component i x).val) = D.disk i ((ε * scale i) • (r • x.val))

namespace SmallBall

variable {ε : ℝ}

def reflect (B : SmallBall D ε) : SmallBall D ε where
  chart := B.chart ∘ Polar.reverse 4
  smooth := B.smooth.comp (Polar.reverse 4).toContinuousLinearEquiv.contDiff.contDiffOn
    (fun _ h => by simpa [mem_ball] using h)
  immersion := by
    intro x hx
    have hr : Polar.reverse 4 x ∈ ball (0 : E 5) 1 := by simpa [mem_ball] using hx
    have hs := (B.smooth.contDiffAt (isOpen_ball.mem_nhds hr)).differentiableAt (by simp)
    rw [fderiv_comp x hs ((Polar.reverse 4).toContinuousLinearEquiv.differentiable _)]
    apply (B.immersion _ hr).comp
    change Injective (fderiv ℝ (Polar.reverse 4).toContinuousLinearEquiv x)
    rw [(Polar.reverse 4).toContinuousLinearEquiv.fderiv]
    exact (Polar.reverse 4).injective
  inj := B.inj.comp (Polar.reverse 4).injective.injOn (fun _ h => by simpa [mem_ball] using h)
  inside := B.inside.comp (fun _ h => by simpa [mem_ball] using h)
  avoids := by
    rintro i x hx hx' ⟨y,hy,he⟩
    exact B.avoids i x hx hx' ⟨Polar.reverse 4 y,by simpa [mem_closedBall] using hy,he⟩
  collar := by
    filter_upwards [B.collar] with r hr i x
    rw [comp_apply,map_smul,reverse_layer,hr]

lemma orient (B : SmallBall D ε) :
    ∃ C : SmallBall D ε, 0 < LinearMap.det (fderiv ℝ C.chart 0).toLinearMap := by
  rcases ((Motion.det_ne_zero _).mp
    (B.immersion 0 (mem_ball_self zero_lt_one))).lt_or_gt with h | h
  · refine ⟨B.reflect,?_⟩
    change 0 < LinearMap.det (fderiv ℝ (B.chart ∘ Polar.reverse 4) 0).toLinearMap
    rw [det_reverse (B.smooth.contDiffAt (ball_mem_nhds _ zero_lt_one))]
    exact neg_pos.mpr h
  · exact ⟨B,h⟩

theorem round (B : SmallBall D ε) (he : 0 < ε) (he' : ε ≤ 1) :
    Nonempty (Round L (unlink m)) := by
  obtain ⟨C,hC⟩ := B.orient
  have hp (i : Fin m) := mul_pos he (scale_pos i)
  choose A hA using fun i : Fin m => shrink_source (hp i)
    ((mul_le_of_le_one_right he.le (scale_le i)).trans he')
  let R : BallChart :=
    { chart := C.chart
      radius := 3/4
      larger := by change (1 : ℝ)/2 < 3/4; norm_num
      smaller := by norm_num
      smooth := C.smooth.mono (ball_subset_ball (by norm_num))
      immersion := fun _ h => C.immersion _ (ball_subset_ball (by norm_num) h)
      inj := C.inj.mono (ball_subset_ball (by norm_num))
      inside := C.inside.mono_left (ball_subset_ball (by norm_num))
      positive := hC }
  suffices Nonempty (InnerBall (reparam D A) (unlink m)) by
    obtain ⟨I⟩ := this
    exact I.round relativeDisk
  refine ⟨⟨R,?_,?_⟩⟩
  · intro i x hx hx'
    exact C.avoids i _ (shrink_outer (hp i) (hA i) hx)
      (preserves_closed _ (by simpa [sourceBall,mem_closedBall] using hx'))
  · filter_upwards [C.collar,Ioo_mem_nhds (show (0 : ℝ) < midpoint from midpoint_pos)
      R.larger] with r hr hr' i x
    change C.chart _ = D.disk i ((A i).map (r • x.val))
    rw [hr,hA i _ (by simpa [norm_smul,abs_of_pos hr'.1] using
      (show r ≤ 3/4 from hr'.2.le))]

end SmallBall

end TwoLink.External.Puncture
