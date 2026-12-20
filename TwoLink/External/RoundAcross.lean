module

public import TwoLink.External.RoundBand
public import TwoLink.External.MorseAcross
public import TwoLink.External.LevelTrack

/-!
# Regular passages on each side of the rounded critical values

Restrict the original middle track. Its image under the comparison
band gives a track through the replacement on either regular interval.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Round
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma round_track_across {a b : ℝ} (hab : a < b)
    (hw : Icc a b ⊆ Icc (c-2*T.W.δ) (c+2*T.W.δ))
    (hv : Icc a b ⊆ {t : ℝ | T.W.δ/2 < |t-c|}) :
    Across T.roundHeight.f a b
      (fun u => T.roundBand.e (T.W.track.go (T.Z.core u,a)))
      (fun u => T.roundBand.e (T.W.track.go (T.Z.core u,b))) := by
  have hb := (hw (right_mem_Icc.mpr hab.le)).2
  have hr := T.roundBand.regular T.roundHeight.smooth hv
    (fun x hx => T.W.track_regular x (hw hx))
  exact (T.roundBand.track (T.W.track.restrict hw) hv).across hab
    (T.roundHeight.compact_band _ (by linarith [T.W.hi,T.W.pos])) hr
    (fun u => ⟨T.Z.core u,rfl,rfl⟩)

theorem round_below {d : ℝ} (hd : 0 < d) (he : d < T.W.δ/8) :
    Across T.roundHeight.f (c-2*T.W.δ) (c-T.W.δ/2-d)
      (fun u => T.roundBand.e (T.W.move (T.Z.core u,-2)))
      (fun u => T.roundBand.e (T.W.move (T.Z.core u,-1/2-d/T.W.δ))) := by
  have ha : c-2*T.W.δ < c-T.W.δ/2-d := by linarith
  have hw : c-T.W.δ/2-d ≤ c+2*T.W.δ := by linarith
  have hv : Icc (c-2*T.W.δ) (c-T.W.δ/2-d) ⊆ {t : ℝ | T.W.δ/2 < |t-c|} := by
    intro t ht
    change T.W.δ/2 < |t-c|
    exact lt_abs.mpr (Or.inr (by linarith [ht.2]))
  have h := T.round_track_across ha (Icc_subset_Icc le_rfl hw) hv
  have h₁ : (c-T.W.δ/2-d-c)/T.W.δ = -1/2-d/T.W.δ := by
    field_simp [T.W.pos.ne'];ring
  simpa only [T.W.track_left,T.W.track_go,h₁,
    show (c-2*T.W.δ-c)/T.W.δ = -2 from (div_eq_iff T.W.pos.ne').mpr (by ring)] using h

theorem round_above {d : ℝ} (hd : 0 < d) (he : d < T.W.δ/8) :
    Across T.roundHeight.f (c+T.W.δ/2+d) (c+2*T.W.δ)
      (fun u => T.roundBand.e (T.W.move (T.Z.core u,1/2+d/T.W.δ)))
      (fun u => T.roundBand.e (T.W.move (T.Z.core u,2))) := by
  have ha : c+T.W.δ/2+d < c+2*T.W.δ := by linarith
  have hw : c-2*T.W.δ ≤ c+T.W.δ/2+d := by linarith
  have hv : Icc (c+T.W.δ/2+d) (c+2*T.W.δ) ⊆ {t : ℝ | T.W.δ/2 < |t-c|} := by
    intro t ht
    change T.W.δ/2 < |t-c|
    exact lt_abs.mpr (Or.inl (by linarith [ht.1]))
  have h := T.round_track_across ha (Icc_subset_Icc hw le_rfl) hv
  have h₁ : (c+T.W.δ/2+d-c)/T.W.δ = 1/2+d/T.W.δ := by
    field_simp [T.W.pos.ne'];ring
  simpa only [T.W.track_right,T.W.track_go,h₁,
    show (c+2*T.W.δ-c)/T.W.δ = 2 from (div_eq_iff T.W.pos.ne').mpr (by ring)] using h

end TwoLink.External.FibreBody.Height.Horizontal
