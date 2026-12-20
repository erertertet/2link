module

public import TwoLink.External.CurveRound

/-!
# Choosing the place to leave the incoming arc

On the part of the curve in a closed rectangle in the target tube,
maximize the height minus a small positive multiple of time. The
maximizer is in the open rectangle and has positive height derivative,
even if it is the last point of the given arc.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Filter Topology Function Metric Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X]
  {b : Sphere 1} {γ : ℝ → X} {T : Tube X} {d r s c e : ℝ}

def box (T : Tube X) (b : Sphere 1) (d r : ℝ) : Set X :=
  T.map '' (closedBall b d ×ˢ Icc (-r) 0)

lemma compact_box (T : Tube X) (b : Sphere 1) (d r : ℝ) : IsCompact (T.box b d r) :=
  ((isCompact_closedBall b d).prod isCompact_Icc).image T.emb.continuous

lemma box_range {x : X} (hx : x ∈ T.box b d r) : x ∈ range T.map :=
  image_subset_range _ _ hx

lemma box_nhds {x : X} (hx : x ∈ range T.map)
    (hb : T.base x ∈ ball b d) (hv : T.scalar x ∈ Ioo (-r) 0) :
    T.box b d r ∈ 𝓝 x := by
  have hc := T.emb.isOpenMap.image_mem_nhds (x := T.coord.symm x)
    (prod_mem_nhds (isOpen_ball.mem_nhds hb) (isOpen_Ioo.mem_nhds hv))
  rw [T.coord_right hx] at hc
  exact mem_of_superset hc (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))

lemma box_interior {x : X} (hd : 0 < d) (hr : r < d^2)
    (hx : x ∈ T.box b d r) (hn : x ∉ T.trace) (hh : -r < T.height b x) :
    T.base x ∈ ball b d ∧ T.scalar x ∈ Ioo (-r) 0 := by
  obtain ⟨⟨a,t⟩,⟨_,ht⟩,rfl⟩ := hx
  have ht' : t < 0 := lt_of_le_of_ne ht.2 (T.map_trace_iff.not.mp hn)
  rw [height_map] at hh
  rw [base_map,scalar_map,mem_ball]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hd.le (by linarith),by linarith [sq_nonneg (dist a b)],ht'⟩

/-- Earlier visits to the rectangle have strictly smaller height.
The whole transition stays in its interior, with vertical clearance. -/
structure Clear (T : Tube X) (γ : ℝ → X) (b : Sphere 1) (d r c e : ℝ) : Prop where
  earlier : ∀ t ∈ Ico 0 c, γ t ∈ T.box b d r → T.height b (γ t) < T.height b (γ c)
  base : ∀ t ∈ Icc c e, T.base (γ t) ∈ ball b d
  low : ∀ t ∈ Icc c e, -r < T.scalar (γ t)
  high : ∀ t ∈ Icc c e, T.scalar (γ t) + (e-c) < 0

variable [ChartedSpace (E 2) X]

lemma exit_interval (hT : T.Smooth)
    (hc : γ c ∈ range T.map) (hb : T.base (γ c) ∈ ball b d)
    (hv : T.scalar (γ c) ∈ Ioo (-r) 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ) (hd : 0 < deriv (T.height b ∘ γ) c)
    (he : ∀ t ∈ Ico 0 c, γ t ∈ T.box b d r → T.height b (γ t) < T.height b (γ c)) :
    ∃ e : ℝ, T.Exit b γ c e ∧ T.Clear γ b d r c e := by
  have hd' : ContinuousAt (deriv (T.height b ∘ γ)) c :=
    ((contMDiffAt_iff_contDiffAt.mp ((hT.height b hc).comp c (hγ c))).derivWithin
      (m := 0) (by simp)).continuousAt
  have hv' := ((hT.scalar hc).comp c (hγ c)).continuousAt
  have h : ∀ᶠ t in 𝓝 c, γ t ∈ range T.map ∧ T.base (γ t) ∈ ball b d ∧
      -r < T.scalar (γ t) ∧ T.scalar (γ t) < T.scalar (γ c)/2 ∧
      t - c < -T.scalar (γ c)/2 ∧ 0 < deriv (T.height b ∘ γ) t := by
    have ht : ContinuousAt (fun t : ℝ => t-c) c := continuousAt_id.sub continuousAt_const
    have hneg : T.scalar (γ c) < 0 := hv.2
    filter_upwards [hγ.continuous.continuousAt.eventually (T.emb.isOpen_range.mem_nhds hc),
      ((hT.base hc).comp c (hγ c)).continuousAt.eventually (isOpen_ball.mem_nhds hb),
      hv'.eventually (Ioi_mem_nhds hv.1),
      hv'.eventually (Iio_mem_nhds (show T.scalar (γ c) < T.scalar (γ c)/2 by linarith)),
      ht.eventually (Iio_mem_nhds (show c-c < -T.scalar (γ c)/2 by linarith)),
      hd'.eventually (Ioi_mem_nhds hd)] with t h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨e,hce,heu⟩ := exists_between hu
  have H := (Icc_subset_Ioo hl heu).trans hsub
  refine ⟨e,⟨hce,fun _ ht => (H ht).1,fun _ _ => hγ _,fun _ ht => (H ht).2.2.2.2.2⟩,
    he,fun _ ht => (H ht).2.1,fun _ ht => (H ht).2.2.1,fun t ht => ?_⟩
  linarith [(H ht).2.2.2.1,(H (right_mem_Icc.mpr hce.le)).2.2.2.2.1]

theorem choose_exit [T2Space X] (hT : T.Smooth)
    (hd : 0 < d) (hr : 0 < r) (hr' : r < d^2) (hs : 0 < s)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ)
    (h₀ : γ 0 ∉ T.box b d r) (h₁ : γ s = T.map (b,-r/4))
    (hn : ∀ t ∈ Ioc 0 s, γ t ∉ T.trace) :
    ∃ c ∈ Ioc 0 s, ∃ e : ℝ, T.Exit b γ c e ∧ T.Clear γ b d r c e := by
  let K := Icc 0 s ∩ γ ⁻¹' T.box b d r
  let k := r/4/s
  let g := T.height b ∘ γ
  let f := fun t => g t - k*t
  have hk : 0 < k := by unfold k; positivity
  have hc : IsCompact K := isCompact_Icc.inter_right
    ((T.compact_box b d r).isClosed.preimage hγ.continuous)
  have hf : ContinuousOn f K := by
    intro t ht
    have hg : ContinuousAt g t :=
      ((hT.height b (box_range ht.2)).comp t (hγ t)).continuousAt
    exact (hg.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hks : s ∈ K := by
    refine ⟨right_mem_Icc.mpr hs.le,?_⟩
    change γ s ∈ T.box b d r
    rw [h₁]
    exact ⟨(b,-r/4),⟨mem_closedBall_self hd.le,by
      change -r/4 ∈ Icc (-r) 0
      constructor <;> linarith⟩,rfl⟩
  obtain ⟨c,hc,hm⟩ := hc.exists_isMaxOn ⟨s,hks⟩ hf
  have hcp : 0 < c := lt_of_le_of_ne hc.1.1 (fun he => h₀ (he.symm ▸ hc.2))
  have hbox : γ c ∈ T.box b d r := hc.2
  have hh : -r < T.height b (γ c) := by
    have hfs : f s = -r/2 := by
      unfold f g k
      rw [comp_apply,h₁,height_map,dist_self,div_mul_cancel₀ _ hs.ne']
      ring
    have he : f s ≤ f c := hm hks
    rw [hfs] at he
    change -r/2 ≤ T.height b (γ c) - k*c at he
    linarith [mul_pos hk hcp]
  obtain ⟨hb,hv⟩ := box_interior hd hr' hbox (hn c ⟨hcp,hc.1.2⟩) hh
  have hg : DifferentiableAt ℝ g c :=
    (contMDiffAt_iff_contDiffAt.mp ((hT.height b (box_range hbox)).comp c (hγ c)))
      |>.differentiableAt (by simp)
  have hd' : 0 < deriv g c := by
    apply hk.trans_le
    apply deriv_lower hg
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcp),
      mem_nhdsWithin_of_mem_nhds (hγ.continuous.continuousAt.preimage_mem_nhds
        (box_nhds (box_range hbox) hb hv))] with t ht ht' hbox'
    exact hm (show t ∈ K from ⟨⟨le_of_lt ht',(le_of_lt ht).trans hc.1.2⟩,hbox'⟩)
  refine ⟨c,⟨hcp,hc.1.2⟩,exit_interval hT (box_range hbox) hb hv hγ hd' ?_⟩
  intro t ht h
  have hh' : T.height b (γ t) - k*t ≤ T.height b (γ c) - k*c :=
    hm (show t ∈ K from ⟨⟨ht.1,ht.2.le.trans hc.1.2⟩,h⟩)
  linarith [mul_lt_mul_of_pos_left ht.2 hk]

end TwoLink.External.Curve.Tube
