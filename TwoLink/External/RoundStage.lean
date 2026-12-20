module

public import TwoLink.External.RoundStageChart
public import TwoLink.External.RoundStageRadius

/-!
# The marked circles of the two stages created by level surgery

Use the specified normal chart at each pole and take the entire
marked circle inside its quadratic region. The parametrizations
then agree exactly with the original circle in the normalized
height window, transported across the outer-band identification.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace Round
open scoped Topology Manifold ContDiff Real

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma pole_stage {k l : ℕ} (b : Sphere 1) (hb : Round.u b = 0)
    (hx : T.site.t.insert (b,0) ∈ T.roundHeight.events)
    (N : Normal 3 T.roundHeight.f (T.site.t.insert (b,0)))
    (hi : N.index = k) (hj : 3-N.index = l) (φ : E 2 → E k × E l)
    (he : ∀ᶠ w : E 2 in 𝓝 0, HEq (N.e (T.site.t.insert (b,w))) (φ (coeff T.W.δ • w))) :
    ∃ A : Stage T.roundHeight.f k l, A.x = T.site.t.insert (b,0) ∧ A.d < T.W.δ/8 ∧
      ∀ a : Sphere 1, A.chart.symm (φ (√A.d • a.val)) =
        T.roundBand.e (T.W.move (T.Z.core a,(1/2+A.d/T.W.δ)*Round.v b)) := by
  have hc : Continuous (fun w : E 2 => T.site.t.insert (b,w)) :=
    T.site.t.insert_open.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : ∀ᶠ w : E 2 in 𝓝 0, T.site.t.insert (b,w) ∈ N.e.source :=
    (hc.continuousAt (x := 0)).eventually (N.e.open_source.eventually_mem N.mem)
  obtain ⟨ε,hε,hd⟩ := small_disk T.W.pos (hs.and he)
  obtain ⟨A,hA,ha,hu⟩ := prescribed_stage N hx hi hj
    (lt_min hε (show 0 < T.W.δ/8 by linarith [T.W.pos]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  obtain ⟨t,ht,ht',hr,hcoeff,hf⟩ := hd A.d ⟨A.positive,h₁⟩
  refine ⟨A,hA,h₂,fun a => ?_⟩
  have h := hu _ (hf a).1 _ (hf a).2
  rw [smul_smul,hcoeff,T.pole_move a b hb ht ht',hr] at h
  exact h

lemma top_event : T.top ∈ T.roundHeight.events := by
  change T.top ∈ points _ _ _
  rw [T.round_points]
  exact Or.inr (Or.inr rfl)

lemma bottom_event : T.bottom ∈ T.roundHeight.events := by
  change T.bottom ∈ points _ _ _
  rw [T.round_points]
  exact Or.inr (Or.inl rfl)

theorem upper_stage :
    ∃ A : Stage T.roundHeight.f 1 2, A.x = T.top ∧ A.d < T.W.δ/8 ∧
      ∀ a, A.waist a =
        T.roundBand.e (T.W.move (T.Z.core a,1/2+A.d/T.W.δ)) := by
  obtain ⟨N,hN,he⟩ := T.upper_normal
  have hh : ∀ᶠ w : E 2 in 𝓝 0, HEq (N.e (T.site.t.insert (north,w)))
      ((0:E 1),coeff T.W.δ • w) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually he] with w hw
    rw [← T.upperChart_disk w]
    exact hw
  obtain ⟨A,ha,hd,hu⟩ := T.pole_stage north north_u T.top_event N hN
    (show 3-N.index = 2 by omega) (fun v => (0,v)) hh
  refine ⟨A,ha,hd,fun a => ?_⟩
  rw [A.waist_coord,hu a,north_v,mul_one]

theorem lower_stage :
    ∃ D : Stage T.roundHeight.f 2 1, D.x = T.bottom ∧ D.d < T.W.δ/8 ∧
      ∀ a, D.footCircle a =
        T.roundBand.e (T.W.move (T.Z.core a,-1/2-D.d/T.W.δ)) := by
  obtain ⟨N,hN,he⟩ := T.lower_normal
  have hh : ∀ᶠ w : E 2 in 𝓝 0, HEq (N.e (T.site.t.insert (south,w)))
      (coeff T.W.δ • w,(0:E 1)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually he] with w hw
    rw [← T.lowerChart_disk w]
    exact hw
  obtain ⟨D,ha,hd,hu⟩ := T.pole_stage south south_u T.bottom_event N hN
    (show 3-N.index = 1 by omega) (fun v => (v,0)) hh
  refine ⟨D,ha,hd,fun a => ?_⟩
  rw [D.foot_coord,hu a,south_v,show (1/2+D.d/T.W.δ)*(-1) = -1/2-D.d/T.W.δ by ring]

end TwoLink.External.FibreBody.Height.Horizontal
