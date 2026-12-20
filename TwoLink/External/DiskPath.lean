module

public import TwoLink.External.DiskExtension

/-!
# Extending an isotopy on a disk, or on its germ at the origin

The equivalence relation of agreement up to ambient diffeomorphism is
locally constant in a smooth family. This is used both for germs and for
a fixed closed subball. The extension of the germ of a disk embedding
suffices for the extension on the entire closed subball by shrinking.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar.Disk

open scoped ContDiff Topology
open Function Set Filter Metric

variable {n : ℕ}

/-- A diffeomorphism supported in the open unit ball carrying one
parametrized map to the other on the specified filter. -/
def Carries (l : Filter (E n)) (f g : E n → E n) : Prop :=
  ∃ A : AmbientMotion n, ∀ᶠ x in l, A.map (f x) = g x

variable {l : Filter (E n)} {f g k : E n → E n}

theorem Carries.refl (l : Filter (E n)) (f : E n → E n) : Carries l f f :=
  ⟨.identity,Eventually.of_forall fun _ => rfl⟩

theorem Carries.symm (h : Carries l f g) : Carries l g f := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A.symm,hA.mono fun x hx => ?_⟩
  rw [← hx]
  exact A.map.symm_apply_apply _

theorem Carries.trans (h : Carries l f g) (h' : Carries l g k) : Carries l f k := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  exact ⟨A.trans B,(hA.and hB).mono fun x hx => (congrArg B.map hx.1).trans hx.2⟩

lemma Carries.precomp (h : Carries l f g) {l' : Filter (E n)} (hk : Tendsto k l' l) :
    Carries l' (f ∘ k) (g ∘ k) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hk.eventually hA⟩

/-- Germs of changes of coordinates that extend to the open unit ball. -/
abbrev Extends (f : E n → E n) : Prop := Carries (𝓝 0) id f

lemma Extends.comp (hf : Extends f) (hg : Extends g)
    (hc : ContinuousAt g 0) (h₀ : g 0 = 0) : Extends (f ∘ g) := by
  have ht := hc.tendsto
  rw [h₀] at ht
  exact Carries.trans hg (hf.precomp ht)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Set P} {F : P → E n → E n} {s t : P}

/-- Smooth isotopies of open disks can be extended on any strictly
smaller closed subball. -/
theorem extend_family [NeZero n] (hS : IsPreconnected S) (hs : s ∈ S) (ht : t ∈ S)
    {a R : ℝ} (ha : 0 < a) (hr : a < R)
    (hf : ∀ u ∈ S, ∀ x ∈ ball (0 : E n) R, ContDiffAt ℝ ∞ (uncurry F) (u,x))
    (hi : ∀ u ∈ S, InjOn (F u) (ball 0 R))
    (hd : ∀ u ∈ S, ∀ x ∈ ball (0 : E n) R, Injective (fderiv ℝ (F u) x))
    (hm : ∀ u ∈ S, MapsTo (F u) (ball 0 R) (ball 0 1)) :
    Carries (𝓟 (closedBall 0 a)) (F s) (F t) := by
  refine hS.induction₂ (fun x y => Carries (𝓟 (closedBall 0 a)) (F x) (F y))
    ?_ (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs ht
  intro x hx
  simpa only [Carries,eventually_principal] using
    local_step hx ha hr hf (hi x hx) (hd x hx) (hm x hx)

/-- A change of coordinates near the origin has a smaller ball where
both injectivity and nonsingularity hold, with image in the unit ball. -/
theorem regular_near_zero (hf : ContDiffAt ℝ ∞ f 0) (h : Injective (fderiv ℝ f 0))
    (h₀ : f 0 ∈ ball 0 1) {R : ℝ} (hr : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ InjOn f (ball 0 r) ∧
      (∀ x ∈ ball (0 : E n) r, Injective (fderiv ℝ f x)) ∧ MapsTo f (ball 0 r) (ball 0 1) := by
  obtain ⟨A,hA⟩ := equiv_derivative hf h
  let e := hf.toOpenPartialHomeomorph f hA (by simp)
  have he : e.source ∈ 𝓝 (0 : E n) :=
    e.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hA (by simp))
  have hu : IsUnit (fderiv ℝ f 0) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨h,(LinearMap.injective_iff_surjective (f := (fderiv ℝ f 0).toLinearMap)).mp h⟩
  have hv := (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds (Units.isOpen.mem_nhds hu)
  have hw := hf.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h₀)
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem he (inter_mem hv (inter_mem hw (ball_mem_nhds (0 : E n) hr))))
  refine ⟨min r R,lt_min hr' hr,min_le_right _ _,?_,?_,?_⟩
  · exact e.injOn.mono fun _ hx => (hsub (ball_subset_ball (min_le_left _ _) hx)).1
  · exact fun _ hx => (ContinuousLinearMap.isUnit_iff_bijective.mp
      (hsub (ball_subset_ball (min_le_left _ _) hx)).2.1).1
  · exact fun _ hx => (hsub (ball_subset_ball (min_le_left _ _) hx)).2.2.1

/-- For germs the radius of injectivity may vary with the parameter. -/
theorem extend_germs [NeZero n] (hS : IsPreconnected S) (hs : s ∈ S) (ht : t ∈ S)
    {R : ℝ} (hr : 0 < R)
    (hf : ∀ u ∈ S, ∀ x ∈ ball (0 : E n) R, ContDiffAt ℝ ∞ (uncurry F) (u,x))
    (hd : ∀ u ∈ S, Injective (fderiv ℝ (F u) 0))
    (hm : ∀ u ∈ S, F u 0 ∈ ball 0 1) : Carries (𝓝 0) (F s) (F t) := by
  refine hS.induction₂ (fun x y => Carries (𝓝 0) (F x) (F y)) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs ht
  intro x hx
  have hf' : ContDiffAt ℝ ∞ (F x) 0 :=
    (hf x hx _ (mem_ball_self hr)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨r,hr',hrR,hi,hd',hm'⟩ := regular_near_zero hf' (hd x hx) (hm x hx) hr
  obtain ⟨a,ha,har⟩ := exists_between hr'
  filter_upwards [local_step (F := F) hx ha har
    (fun u hu _ hz => hf u hu _ (ball_subset_ball hrR hz)) hi hd' hm'] with y hy
  obtain ⟨A,hA⟩ := hy
  exact ⟨A,eventually_of_mem (closedBall_mem_nhds _ ha) hA⟩


/-- First deform the center, then the nonlinear part of the germ. -/
theorem from_linear [NeZero n] {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hm : f 0 ∈ ball 0 1)
    (hi : Injective (fderiv ℝ f 0)) (he : Extends (fderiv ℝ f 0)) : Extends f := by
  let D := fderiv ℝ f 0
  let v := f 0
  let A (w x : E n) := w + D x
  have hs : Carries (𝓝 0) (A 0) (A v) := by
    refine extend_germs (convex_ball (0 : E n) 1).isPreconnected
      (mem_ball_self zero_lt_one) hm hR ?_ ?_ ?_
    · intro u hu x _
      exact contDiffAt_fst.add (D.contDiff.contDiffAt.comp _ contDiffAt_snd)
    · intro u _
      have h : HasFDerivAt (A u) D 0 := D.hasFDerivAt.const_add u
      rw [h.fderiv]
      exact hi
    · simp [A]
  have hA : Extends (A v) := he.trans (by simpa [A,D,v] using hs)
  let B (t : ℝ) (x : E n) := A v x + t • (f x - A v x)
  have hb : Carries (𝓝 0) (B 0) (B 1) := by
    refine extend_germs isPreconnected_univ (mem_univ _) (mem_univ _) hR ?_ ?_ ?_
    · intro t _ x hx
      have ha : ContDiffAt ℝ ∞ (fun p : ℝ × E n => A v p.2) (t,x) :=
        contDiffAt_const.add (D.contDiff.contDiffAt.comp _ contDiffAt_snd)
      have hfx : ContDiffAt ℝ ∞ (fun p : ℝ × E n => f p.2) (t,x) :=
        ContDiffAt.comp (f := Prod.snd) (g := f) (t,x)
          (hf.contDiffAt (isOpen_ball.mem_nhds hx)) contDiffAt_snd
      exact ha.add (contDiffAt_fst.smul (hfx.sub ha))
    · intro t _
      have h : HasFDerivAt (A v) D 0 := D.hasFDerivAt.const_add v
      have h' : HasFDerivAt f D 0 :=
        ((hf.contDiffAt (ball_mem_nhds _ hR)).differentiableAt (by simp)).hasFDerivAt
      have e : HasFDerivAt (B t) (D + t • (D-D)) 0 := h.add ((h'.sub h).const_smul t)
      rw [e.fderiv,sub_self,smul_zero,add_zero]
      exact hi
    · intro t _
      simpa [B,A,v] using hm
  apply Carries.trans hA
  simpa [B] using hb

/-- Shrink a parametrized disk while staying inside its original image. -/
theorem shrink [NeZero n] {R a : ℝ} (ha : 0 < a) (hr : a < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hd : ∀ x ∈ ball (0 : E n) R, Injective (fderiv ℝ f x))
    (hm : MapsTo f (ball 0 R) (ball 0 1)) {c : ℝ} (hp : 0 < c) (hle : c ≤ 1) :
    Carries (𝓟 (closedBall 0 a)) f (fun x => f (c • x)) := by
  let H (u : ℝ) (x : E n) := f (u • x)
  have hm' {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {x : E n} (hx : x ∈ ball 0 R) :
      u • x ∈ ball (0 : E n) R := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2)
      (by simpa [mem_ball] using hx)
  have he : H 1 = f := by ext1 x; simp [H]
  suffices Carries (𝓟 (closedBall 0 a)) (H 1) (H c) by
    rw [he] at this
    exact this
  refine extend_family isPreconnected_Ioc (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from
    ⟨zero_lt_one,le_rfl⟩) ⟨hp,hle⟩ ha hr ?_ ?_ ?_ ?_
  · intro u hu x hx
    exact ContDiffAt.comp (f := fun p : ℝ × E n => p.1 • p.2) (g := f) (u,x)
      (hf.contDiffAt (isOpen_ball.mem_nhds (hm' hu hx))) (contDiffAt_fst.smul contDiffAt_snd)
  · intro u hu x hx y hy eq
    exact smul_right_injective _ hu.1.ne' (hi (hm' hu hx) (hm' hu hy) eq)
  · intro u hu x hx
    have hdf := ((hf.contDiffAt (isOpen_ball.mem_nhds (hm' hu hx))).differentiableAt
      (by simp)).hasFDerivAt
    have h : HasFDerivAt (H u) ((fderiv ℝ f (u • x)).comp
        (u • ContinuousLinearMap.id ℝ (E n))) x :=
      hdf.comp x ((hasFDerivAt_id _).const_smul u)
    rw [h.fderiv]
    exact (hd _ (hm' hu hx)).comp (smul_right_injective _ hu.1.ne')
  · exact fun _ hu _ hx => hm (hm' hu hx)


/-- An extension near the origin implies an extension on any smaller
closed subball. Shrink in the embedding chart, then undo the shrinking
in the standard coordinates. -/
theorem extend_disk [NeZero n] {R a : ℝ} (ha : 0 < a) (hr : a < R) (hu : R ≤ 1)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hd : ∀ x ∈ ball (0 : E n) R, Injective (fderiv ℝ f x))
    (hm : MapsTo f (ball 0 R) (ball 0 1)) (he : Extends f) :
    Carries (𝓟 (closedBall 0 a)) f id := by
  obtain ⟨A,hA⟩ := he.symm
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hA
  let c := min δ 1
  have cp : 0 < c := lt_min hδ zero_lt_one
  have cu : c ≤ 1 := min_le_right _ _
  have hc := shrink ha hr hf hi hd hm cp cu
  have he' : Carries (𝓟 (closedBall 0 a)) (fun x => f (c • x)) (fun x => c • x) := by
    refine ⟨A,eventually_principal.mpr ?_⟩
    intro x hx
    have hx' : ‖x‖ < 1 := (by simpa [mem_closedBall] using hx : ‖x‖ ≤ a).trans_lt
      (hr.trans_le hu)
    apply hsub (a := c • x)
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    exact (mul_lt_of_lt_one_right cp hx').trans_le (min_le_left _ _)
  apply (hc.trans he').trans
  apply Carries.symm
  exact shrink (f := id) ha hr contDiff_id.contDiffOn (injOn_id _)
    (fun x _ => by rw [fderiv_id]; exact injective_id)
    (fun _ hx => ball_subset_ball hu hx) cp cu

/-- Positive linear germs are the only remaining input to the relative
disk theorem. -/
theorem relative_of_linear
    (hl : ∀ A : E 5 →L[ℝ] E 5, 0 < LinearMap.det A.toLinearMap → Extends A) :
    RelativeDisk := by
  intro e
  have h₀ : 0 < e.radius := lt_trans (show (0 : ℝ) < midpoint from midpoint_pos) e.larger
  have hx : (0 : E 5) ∈ ball 0 e.radius := mem_ball_self h₀
  have he := from_linear h₀ e.smooth (e.inside hx) (e.immersion 0 hx) (hl _ e.positive)
  obtain ⟨a,ha,har⟩ := exists_between e.larger
  obtain ⟨A,hA⟩ := extend_disk (lt_trans (show (0 : ℝ) < midpoint from midpoint_pos) ha)
    har e.smaller.le e.smooth e.inj e.immersion e.inside he
  exact ⟨A,a,ha,har,fun x hx => eventually_principal.mp hA x (ball_subset_closedBall hx)⟩

end TwoLink.External.Polar.Disk
