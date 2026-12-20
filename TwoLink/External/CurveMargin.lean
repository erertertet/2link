module

public import TwoLink.External.CurveRoutes

/-!
# The two joins stay away from the first circle

At each endpoint of the ribbon the first circle is absent. This holds
uniformly for all sufficiently small widths, even in the part where
the new annulus widens to a full turn.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T U Z : Tube X} {b : Sphere 1} {W : Window} {L w e : ℝ} {R : ℝ × ℝ → X} {γ : ℝ → X}

def joinPoint (U : Tube X) (b : Sphere 1) (W : Window) (s a r q e : ℝ) :=
  U.map (rotate (r + q * (a + e * (r-W.m) - r)) b,s)

def margin (T U : Tube X) (b : Sphere 1) (W : Window) (L : ℝ)
    (R : ℝ × ℝ → X) (e : ℝ) :=
  ∀ r ∈ Icc 0 W.d, ∀ q ∈ Icc (0:ℝ) 1,
    ((W.time L r ≤ e ∨ L-e ≤ W.time L r) →
      R (W.time L r,0) ∉ T.trace ∧ R (W.time L r,e*(r-W.m)) ∉ T.trace) ∧
    (W.time L r ≤ e → U.joinPoint b W (W.time L r) W.d r q e ∉ T.trace) ∧
    (L-e ≤ W.time L r → U.joinPoint b W (W.time L r-L) 0 r q e ∉ T.trace)

omit [ChartedSpace (E 2) X] in
lemma join_continuous {A : Type} [TopologicalSpace A] {s r q v : A → ℝ}
    (U : Tube X) (b : Sphere 1) (W : Window) (a : ℝ)
    (hs : Continuous s) (hr : Continuous r) (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z => U.joinPoint b W (s z) a (r z) (q z) (v z)) :=
  U.emb.continuous.comp (((rotate_local b).contMDiff.continuous.comp
    (hr.add (hq.mul ((continuous_const.add (hv.mul (hr.sub continuous_const))).sub hr)))).prodMk hs)

omit [ChartedSpace (E 2) X] in
lemma join_base (U : Tube X) (b : Sphere 1) (W : Window) (a q : ℝ) :
    U.joinPoint b W 0 a a q 0 = U.round b a := by simp [joinPoint,round,core]

theorem Layout.margin_small [T2Space X] (h : Layout T U b W L w R γ) :
    ∀ᶠ e in 𝓝 (0:ℝ), T.margin U b W L R e := by
  let K := Icc 0 W.d ×ˢ Icc (0:ℝ) 1
  let t (z : (ℝ × ℝ) × ℝ) := W.time L z.1.1
  let v (z : (ℝ × ℝ) × ℝ) := z.2 * (z.1.1-W.m)
  let A (z : (ℝ × ℝ) × ℝ) := U.joinPoint b W (t z) W.d z.1.1 z.1.2 z.2
  let B (z : (ℝ × ℝ) × ℝ) := U.joinPoint b W (t z-L) 0 z.1.1 z.1.2 z.2
  let P (z : (ℝ × ℝ) × ℝ) :=
    ((t z ≤ z.2 ∨ L-z.2 ≤ t z) → R (t z,0) ∉ T.trace ∧ R (t z,v z) ∉ T.trace) ∧
    (t z ≤ z.2 → A z ∉ T.trace) ∧ (L-z.2 ≤ t z → B z ∉ T.trace)
  suffices hp : ∀ y ∈ K, ∀ᶠ z in 𝓝 (y,(0:ℝ)), P z by
    filter_upwards [uniform_fibre (isCompact_Icc.prod isCompact_Icc) hp] with d hd r hr q hq
    exact hd (r,q) ⟨hr,hq⟩
  have ht : Continuous t := (W.time_smooth L).continuous.comp continuous_fst.fst
  have hv : Continuous v := by unfold v;fun_prop
  have hA : Continuous A :=
    join_continuous _ _ _ _ ht continuous_fst.fst continuous_fst.snd continuous_snd
  have hB : Continuous B :=
    join_continuous _ _ _ _ (ht.sub continuous_const) continuous_fst.fst continuous_fst.snd continuous_snd
  rintro ⟨r,q⟩ ⟨hr,hq⟩
  change r ∈ Icc 0 W.d at hr
  let y := ((r,q),(0:ℝ))
  have hR : ContinuousAt R (t y,0) :=
    (h.collar.chart _ (W.time_range h.bridge.pos r) _ (by simpa using h.collar.pos.le)).contMDiffAt.continuousAt
  have h₀ : ContinuousAt (fun z => R (t z,0)) y :=
    hR.comp (f := fun z => (t z,0)) (ht.prodMk continuous_const).continuousAt
  have h₁ : ContinuousAt (fun z => R (t z,v z)) y := by
    have hh : ContinuousAt R (t y,v y) := by simpa [v,y] using hR
    exact hh.comp (f := fun z => (t z,v z)) (ht.prodMk hv).continuousAt
  have below (ha : t y = 0 → R (t y,0) ∉ T.trace ∧ A y ∉ T.trace) :
      ∀ᶠ z in 𝓝 y, t z ≤ z.2 → (R (t z,0) ∉ T.trace ∧ R (t z,v z) ∉ T.trace) ∧ A z ∉ T.trace := by
    rcases (W.time_range h.bridge.pos r).1.eq_or_lt with he|he
    · obtain ⟨hh,hk⟩ := ha he.symm
      have hh' : R (t y,v y) ∉ T.trace := by simpa [v,y] using hh
      filter_upwards [h₀.eventually (T.open_compl.mem_nhds hh),
        h₁.eventually (T.open_compl.mem_nhds hh'),
        hA.continuousAt.eventually (T.open_compl.mem_nhds hk)] with z hz hu hw _
      exact ⟨⟨hz,hu⟩,hw⟩
    filter_upwards [continuousAt_snd.eventually_lt ht.continuousAt
      (show y.2 < t y from he)] with z hz h'
    exact False.elim (hz.not_ge h')
  have above (hb : t y = L → R (t y,0) ∉ T.trace ∧ B y ∉ T.trace) :
      ∀ᶠ z in 𝓝 y, L-z.2 ≤ t z → (R (t z,0) ∉ T.trace ∧ R (t z,v z) ∉ T.trace) ∧ B z ∉ T.trace := by
    rcases (W.time_range h.bridge.pos r).2.eq_or_lt with he|he
    · obtain ⟨hh,hk⟩ := hb he
      have hh' : R (t y,v y) ∉ T.trace := by simpa [v,y] using hh
      filter_upwards [h₀.eventually (T.open_compl.mem_nhds hh),
        h₁.eventually (T.open_compl.mem_nhds hh'),
        hB.continuousAt.eventually (T.open_compl.mem_nhds hk)] with z hz hu hw _
      exact ⟨⟨hz,hu⟩,hw⟩
    filter_upwards [ht.continuousAt.eventually_lt (continuous_const.sub continuous_snd).continuousAt
      (show t y < L-y.2 by change W.time L r < L-0;simpa using he)] with z hz h'
    exact False.elim (hz.not_ge h')
  have ha : t y = 0 → R (t y,0) ∉ T.trace ∧ A y ∉ T.trace := by
    intro he
    have he' := (W.time_anti h.bridge.pos).injOn hr (right_mem_Icc.mpr W.pos.le)
      (he.trans (W.time_end L).symm)
    unfold A
    rw [he,h.along _ (left_mem_Icc.mpr h.bridge.pos.le),h.bridge.start]
    exact ⟨h.right,by change U.joinPoint b W 0 W.d r q 0 ∉ _;rw [he',join_base];exact h.right⟩
  have hb : t y = L → R (t y,0) ∉ T.trace ∧ B y ∉ T.trace := by
    intro he
    have he' := (W.time_anti h.bridge.pos).injOn hr (left_mem_Icc.mpr W.pos.le)
      (he.trans (W.time_zero L).symm)
    unfold B
    rw [he,h.along _ (right_mem_Icc.mpr h.bridge.pos.le),h.bridge.stop,sub_self]
    exact ⟨by simpa [round] using h.left,by
      change U.joinPoint b W 0 0 r q 0 ∉ _;rw [he',join_base];exact h.left⟩
  filter_upwards [below ha,above hb] with z hz hu
  exact ⟨fun g => g.elim (fun h => (hz h).1) (fun h => (hu h).1),
    fun g => (hz g).2,fun g => (hu g).2⟩

end TwoLink.External.Curve.Tube
