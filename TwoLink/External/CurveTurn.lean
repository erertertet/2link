module

public import TwoLink.External.CurveMargin

/-!
# Effect of the negative twist on the original circle

The complementary interval is fixed pointwise. Along the interval in
the wide fibre the twist follows the ribbon in reverse order, with all
possible intersections confined to the open part of the ribbon.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube.Wrap

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X] [T2Space X]
  {T U Z : Tube X} {b : Sphere 1} {W : Window} {L w e : ℝ}
  {R : ℝ × ℝ → X} {r t : ℝ}
  (h : U.Wrap Z b W L w R e e)

def turn : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X := twist h.smooth W.valid

lemma dehn : Z.Dehn h.turn (-1) := twist_dehn h.smooth W.valid

lemma turn_formula {u : ℝ} (hu : W.m + spread u = r) :
    h.turn (U.round b r) = Z.map (rotate (W.time L r/L) b,u) := by
  have ht : W.time L r / L = -W.flow r + 1 := by
    rw [Window.time,mul_div_cancel_left₀ _ h.period.ne'];ring
  rw [ht,rotate_add,rotate_one,← hu,round,← h.fibre,turn,twist_map]
  rfl

lemma turn_away (hr : r ∈ Ioo W.d 1) : h.turn (U.round b r) = U.round b r := by
  by_cases hp : U.round b r ∈ range Z.map
  · obtain ⟨⟨x,u⟩,he⟩ := hp
    have hx : x = b := (h.fibre_iff x u).mp (he.symm ▸ U.core_mem _)
    subst x
    have ha := U.core_injective ((h.fibre u).symm.trans he)
    rw [← he,turn,twist_map,Window.profile]
    rcases le_or_gt (W.m + spread u) 0 with hl|hl
    · rw [W.flow_before hl,neg_zero,rotate_zero]
    rcases le_or_gt W.d (W.m + spread u) with hu|hu
    · rw [W.flow_after hu,rotate_neg_one]
    have hv := rotate_inj (r := W.m + spread u) (s := r) (by linarith [hr.1])
      (by linarith [hr.2]) ha
    linarith [hr.1]
  exact twist_out _ _ hp

lemma turn_side (hr : r ∈ Icc 0 W.d) (ht : W.time L r ∈ Ioo e (L-e)) :
    h.turn (U.round b r) = leaf (returnArc W L R) e r := by
  obtain ⟨u,hu⟩ := W.cover hr
  have he : spread u = r - W.m := by linarith
  rw [h.turn_formula hu,h.side _ _ ht.1 ht.2,he]
  rfl

lemma turn_before (hr : r ∈ Icc 0 W.d) (ht : W.time L r ≤ e) :
    h.turn (U.round b r) = U.joinPoint b W (W.time L r) W.d r (smoothTransition (W.time L r/e)) e := by
  obtain ⟨u,hu⟩ := W.cover hr
  have hp : 0 ≤ W.time L r := (W.time_range h.period r).1
  have hc : |W.time L r| < 2*e := by rw [abs_of_nonneg hp];linarith [h.pos]
  rw [h.turn_formula hu,h.center _ _ hc,joinPoint]
  congr 3
  unfold Window.angle Window.center Window.width
  rw [smoothTransition.zero_of_nonpos (neg_nonpos.mpr (div_nonneg hp h.pos.le))]
  rw [← hu]
  ring

lemma turn_after (hr : r ∈ Icc 0 W.d) (ht : L-e ≤ W.time L r) :
    h.turn (U.round b r) = U.joinPoint b W (W.time L r-L) 0 r
      (smoothTransition (-( (W.time L r-L)/e))) e := by
  obtain ⟨u,hu⟩ := W.cover hr
  have hp : W.time L r-L ≤ 0 := sub_nonpos.mpr (W.time_range h.period r).2
  have hc : |W.time L r-L| < 2*e := by rw [abs_of_nonpos hp];linarith [h.pos]
  have he : rotate (W.time L r/L) b = rotate ((W.time L r-L)/L) b :=
    rotate_eq_iff.mpr ⟨1,by rw [sub_div,div_self h.period.ne',Int.cast_one,sub_add_cancel]⟩
  rw [h.turn_formula hu,he,h.center _ _ hc,joinPoint]
  congr 3
  unfold Window.angle Window.center Window.width
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hp h.pos.le)]
  rw [← hu]
  ring

lemma turn_neck (hs : T.margin U b W L R e) (hr : r ∈ Icc 0 W.d)
    (hp : h.turn (U.round b r) ∈ T.trace) : W.time L r ∈ Ioo e (L-e) := by
  constructor
  · by_contra! he
    rw [h.turn_before hr he] at hp
    exact (hs _ hr _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩).2.1 he hp
  · by_contra! he
    rw [h.turn_after hr he] at hp
    exact (hs _ hr _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩).2.2 he hp

end TwoLink.External.Curve.Tube.Wrap
