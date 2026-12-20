module

public import TwoLink.External.PunctureLatitude
public import TwoLink.External.PunctureView

/-!
# Simultaneous angular coordinates near all disk centers

One global diffeomorphism of the angular plane makes the projected disks
horizontal and preserves their parametrizations near the centers. A
single positive radius then controls all these patches.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology
open Function Set Filter Metric Polar

variable {m : ℕ} {L : TwoLink m} {D : SliceDisks L}

lemma slope_gap {i j : Fin m} (h : i ≠ j) : 1 ≤ |slope i - slope j| := by
  have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold slope
  rcases hn.lt_or_gt with hs | hs
  · rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+i.val ≤ j.val by omega))
  · apply le_trans _ (le_abs_self _)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+j.val ≤ i.val by omega))

structure Projection (D : SliceDisks L) extends Perspective D where
  G : Motion 4
  germ : ∀ i, ∀ᶠ z in 𝓝 (0 : E 3), G.map (stack 3 (z,slope i)) = toPerspective.dir i z

lemma exists_projection (D : SliceDisks L) (hm : 2 ≤ m) : Nonempty (Projection D) := by
  obtain ⟨P⟩ := exists_perspective D hm
  let x (i : Fin m) := stack 3 (0,slope i)
  have hx : Injective x := fun _ _ h => slope_inj (congrArg Prod.snd ((stack 3).injective h))
  have hs (i) : ContDiffOn ℝ ∞ (P.dir i) sourceBall :=
    fun _ h => (P.dir_smooth i h).contDiffWithinAt
  obtain ⟨G,hG⟩ := Motion.match_germs hx P.distinct (closedBall_mem_nhds _ zero_lt_one)
    hs P.regular
  refine ⟨⟨P,G,fun i => ?_⟩⟩
  filter_upwards [hG i] with z hz
  simpa [x,← map_add,Prod.mk_add_mk] using hz

namespace Projection

variable (P : Projection D)

def ray (u : Base) := P.G.map (stack 3 u)

lemma ray_smooth : ContDiff ℝ ∞ P.ray :=
  P.G.smooth.comp (stack 3).contDiff

lemma ray_inj : Injective P.ray := P.G.map.injective.comp (stack 3).injective

lemma center (i : Fin m) : P.ray (0,slope i) = P.dir i 0 := (P.germ i).self_of_nhds

lemma isolate (i : Fin m) :
    ∀ᶠ u in 𝓝 ((0,slope i) : Base), ∀ j, ∀ x ∈ sourceBall,
      P.dir j x = P.ray u → j = i ∧ x = u.1 ∧ u.2 = slope i := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (P.germ i)
  have ht := P.ray_smooth.continuous.continuousAt (x := (0,slope i)) |>.tendsto
  rw [P.center] at ht
  filter_upwards [ht.eventually (P.separate isOpen_ball (mem_ball_self hr) i)]
    with u hu j x hx he
  obtain ⟨rfl,hx'⟩ := hu j x hx he
  have e : P.ray (x,slope j) = P.ray u := (hsub hx').trans he
  rw [← P.ray_inj e]
  exact ⟨rfl,rfl,rfl⟩

def Patch (i : Fin m) (u : Base) (t : ℝ) : Prop :=
  P.ray (u.1,slope i) = P.dir i u.1 ∧
  (∀ j, ∀ x ∈ sourceBall, P.dir j x = P.ray u → j = i ∧ x = u.1 ∧ u.2 = slope i) ∧
  0 < P.depth i u.1 + t ∧ P.point (P.ray u) (P.depth i u.1 + t) ∈ ball 0 1

lemma patch_near (i : Fin m) : ∀ᶠ x in 𝓝 (((0,slope i),0) : Body), P.Patch i x.1 x.2 := by
  let c : Body := ((0,slope i),0)
  have hd : ContinuousAt (fun x : Body => P.depth i x.1.1 + x.2) c :=
    ((P.depth_smooth i zero_mem).continuousAt.comp (f := fun x : Body => x.1.1) (x := c)
      (continuous_fst.fst.continuousAt (x := c))).add continuous_snd.continuousAt
  have hp : ContinuousAt (fun x : Body =>
      P.point (P.ray x.1) (P.depth i x.1.1 + x.2)) c := by
    have h := P.ray_smooth.continuous.comp (continuous_fst (Y := ℝ))
    unfold Perspective.point
    exact continuousAt_const.add (hd.smul (P.J.continuous.continuousAt.comp
      (h.continuousAt.prodMk_nhds continuousAt_const)))
  have h₀ : 0 < P.depth i c.1.1 + c.2 := by
    simpa [c,Perspective.depth] using P.pos i 0 zero_mem
  have h₁ : P.point (P.ray c.1) (P.depth i c.1.1 + c.2) ∈ ball 0 1 := by
    simp only [c,P.center,add_zero,P.reconstruct i zero_mem]
    exact D.inside i (mem_ball_self zero_lt_one)
  filter_upwards [(continuous_fst.fst.continuousAt (x := c)).eventually (P.germ i),
    (continuous_fst.continuousAt (x := c)).eventually (P.isolate i),
    hd.eventually (lt_mem_nhds h₀),hp.eventually (isOpen_ball.mem_nhds h₁)]
    with x hx hx' hx'' hx'''
  exact ⟨hx,hx',hx'',hx'''⟩


/-- The same radius works for every component and in all three coordinates.
The bound by one half separates the slope intervals. -/
structure Radius (P : Projection D) where
  r : ℝ
  pos : 0 < r
  bound : r < 1/2
  patch : ∀ i u t, ‖u.1‖ ≤ r → |u.2 - slope i| < r → |t| ≤ r → P.Patch i u t

theorem radius : Nonempty (Radius P) := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ closedBall (((0,slope i),0) : Body) r,
      P.Patch i x.1 x.2 := by
    rw [eventually_all]
    intro i
    obtain ⟨a,ha,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (P.patch_near i)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hr x hx
    exact hsub (closedBall_subset_closedBall hr.le hx)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨r,hr,hb,hp'⟩ := (hp.and (hu.and h)).exists
  refine ⟨⟨r,hr,hb,fun i u t h₁ h₂ h₃ => hp' i (u,t) ?_⟩⟩
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le (by simpa using h₁) (by simpa [Real.dist_eq] using h₂.le))
    (by simpa [Real.dist_eq] using h₃)

def region (Q : ℝ) := sourceBall ×ˢ Icc (-Q) Q

def Low (u : Base) (d : ℝ) : Prop :=
  P.point (P.ray u) d ∈ ball 0 1 ∧ ∀ i, ∀ x ∈ sourceBall, d < P.depth i x


private lemma compact_tube {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {S : Set (ℝ × X)} (ho : IsOpen S) (hs : ∀ x ∈ K, ((0:ℝ),x) ∈ S) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ K, (d,x) ∈ S := by
  have h : ({0} : Set ℝ) ×ˢ K ⊆ S := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    change d = 0 at hd
    subst d
    exact hs x hx
  obtain ⟨U,V,hU,_,h₀,hK,hsub⟩ := generalized_tube_lemma isCompact_singleton hc ho h
  filter_upwards [hU.mem_nhds (h₀ (mem_singleton 0))] with d hd x hx
  exact hsub ⟨hd,hK hx⟩

lemma depth_lower :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ i, ∀ x ∈ sourceBall, d < P.depth i x := by
  let S := {x : ℝ × E 5 | x.1 < P.h (x.2 - P.p)}
  have ho : IsOpen S := isOpen_lt continuous_fst
    (P.h.continuous.comp (continuous_snd.sub continuous_const))
  have hs : ∀ y ∈ filled D, ((0:ℝ),y) ∈ S := by
    intro y hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact P.pos i z hz
  filter_upwards [compact_tube (compact_filled D) ho hs] with d hd i x hx
  exact hd _ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)

lemma low_near (Q : ℝ) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ u ∈ region Q, P.Low u d := by
  have hc : IsCompact (region Q) := (isCompact_closedBall _ _).prod isCompact_Icc
  let f (x : ℝ × Base) := P.point (P.ray x.2) x.1
  have hf : Continuous f := by
    have ha := P.ray_smooth.continuous.comp (continuous_snd (X := ℝ))
    exact continuous_const.add (continuous_fst.smul
      (P.J.continuous.comp (ha.prodMk continuous_const)))
  have hs : ∀ u ∈ region Q, ((0:ℝ),u) ∈ f ⁻¹' ball 0 1 := by
    intro u _
    simpa [f,Perspective.point] using P.inside
  filter_upwards [compact_tube hc (isOpen_ball.preimage hf) hs,P.depth_lower] with d hd h u hu
  exact ⟨hd u hu,h⟩


/-- A thin layer of the chart near the viewpoint misses every disk. -/
structure Background (R : Radius P) (Q : ℝ) where
  δ : ℝ
  pos : 0 < δ
  bound : δ ≤ R.r
  low : ∀ u ∈ region Q, ∀ t : ℝ, |t| ≤ 1 → P.Low u (δ * (2+t))

theorem background (R : Radius P) (Q : ℝ) : Nonempty (Background P R Q) := by
  obtain ⟨a,ha,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (P.low_near Q)
  let δ := min R.r (a/3)
  have hp : 0 < δ := lt_min R.pos (by positivity)
  refine ⟨⟨δ,hp,min_le_left _ _,fun u hu t ht => ?_⟩⟩
  have hh := abs_le.mp ht
  have hb : δ * (2+t) ∈ closedBall (0 : ℝ) a := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    have hδ : δ ≤ a/3 := min_le_right _ _
    constructor <;> nlinarith
  exact hsub hb u hu

end Projection

end TwoLink.External.Puncture
