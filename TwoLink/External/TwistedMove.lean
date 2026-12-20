module

public import TwoLink.External.TwistedMoveMap

/-!
# Passage through the twisted regular band

The product chart on the new band is injective, covers the two middle
height units on either side, and carries the upper surface down by
one negative Dehn twist.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Twisted
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma travel_distinct {q : Y.Space × ℝ} (hq : |q.2| < 8) (ho : q.1 ∉ range T.Z.map)
    (z : Patch 1 1) : T.travel q ≠ T.travel (T.band z) := by
  rw [T.travel_off ho,T.travel_band,
    T.site.twisted.t.transfer_eq (T.old_off hq ho)]
  intro he
  exact T.move_off hq ho ⟨_,(T.site.twisted.t.keep_eq_insert.mp he).2.symm⟩

lemma travel_inj : InjOn T.travel (univ ×ˢ Ioo (-3:ℝ) 3) := by
  intro q hq p hp he
  have hq' : |q.2| < 8 := (abs_lt.mpr hq.2).trans (by norm_num : (3:ℝ) < 8)
  have hp' : |p.2| < 8 := (abs_lt.mpr hp.2).trans (by norm_num : (3:ℝ) < 8)
  by_cases h : q.1 ∈ range T.Z.map
  · obtain ⟨z,rfl⟩ := (T.band_range _).mpr h
    by_cases h' : p.1 ∈ range T.Z.map
    · obtain ⟨u,rfl⟩ := (T.band_range _).mpr h'
      rw [T.travel_band,T.travel_band] at he
      exact congrArg T.band (incoming.injective (T.site.twisted.t.insert_open.injective he))
    exact False.elim (T.travel_distinct hp' h' z he.symm)
  by_cases h' : p.1 ∈ range T.Z.map
  · obtain ⟨u,rfl⟩ := (T.band_range _).mpr h'
    exact False.elim (T.travel_distinct hq' h u he)
  rw [T.travel_off h,T.travel_off h'] at he
  exact T.W.move_inj hq' hp' (T.site.twisted.t.transfer_inj
    (T.old_off hq' h) (T.old_off hp' h') he)

lemma travel_full_keep (x : T.site.twisted.t.old)
    (hx : |T.twistedHeight.f (T.site.twisted.t.keep x) - c| ≤ 2*T.W.δ) :
    ∃ q, |q.2| < 3 ∧ T.travel q = T.site.twisted.t.keep x := by
  rw [← T.site.twisted.t.transfer_val,T.twisted_transfer x.property] at hx
  obtain ⟨q,hq,he⟩ := T.W.move_full (x := x.val) (by linarith [T.W.pos])
  rw [← he,T.W.move_value q hq,add_sub_cancel_left,abs_mul,abs_of_pos T.W.pos,mul_comm] at hx
  have hl : |q.2| < 3 :=
    ((mul_le_mul_iff_left₀ T.W.pos).mp hx).trans_lt (by norm_num)
  rw [← T.site.twisted.t.transfer_val,← he]
  by_cases h : q.1 ∈ range T.Z.map
  · obtain ⟨z,rfl⟩ := (T.band_range _).mpr h
    rw [T.move_band z hl.le]
    have hz : z.2 ≠ 0 := T.old_band.mp (by rw [← T.move_band z hl.le,he];exact x.property)
    obtain ⟨u,hu⟩ := shift_surj z
    have he' : u.2 = z.2 := show (shift u).2 = z.2 from congrArg Prod.snd hu
    have hu' : |(T.band u).2| < 3 := by
      rw [T.band_eq,he']
      exact hl
    exact ⟨T.band u,hu',by rw [T.travel_shift (he'.trans_ne hz),hu]⟩
  exact ⟨q,hl,T.travel_off h⟩

lemma travel_full (y : T.site.twisted.result.X)
    (hy : |T.twistedHeight.f y-c| ≤ 2*T.W.δ) :
    ∃ q, |q.2| < 3 ∧ T.travel q = y := by
  rcases T.site.twisted.t.cover y with ⟨x,rfl⟩|⟨z,rfl⟩
  · exact T.travel_full_keep x hy
  obtain ⟨u,hu⟩ := incoming.surjective z
  have he : T.travel (T.band u) = T.site.twisted.t.insert z := by
    rw [T.travel_band];exact congrArg T.site.twisted.t.insert hu
  rw [← he,T.travel_value_band,add_sub_cancel_left] at hy
  exact ⟨T.band u,T.time_inner hy,he⟩

def downward : Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ Y.Space := Curve.Tube.twist T.smooth profile_valid

lemma downward_dehn : T.Z.Dehn T.downward (-1) :=
  Curve.Tube.twist_dehn _ _

lemma upward_inside (x : Sphere 1) (u : ℝ) :
    T.downward.symm (T.Z.map (x,u)) = T.Z.map (Curve.rotate (-profile u) x,u) := by
  apply (show Injective (fun x => T.downward x) from T.downward.injective)
  dsimp only
  rw [Diffeomorph.apply_symm_apply,downward,Curve.Tube.twist_map,Curve.rotate_neg']

lemma upward_outside {x : Y.Space} (hx : x ∉ range T.Z.map) :
    T.downward.symm x = x := by
  apply (show Injective (fun x => T.downward x) from T.downward.injective)
  dsimp only
  rw [Diffeomorph.apply_symm_apply,downward,Curve.Tube.twist_out _ _ hx]

lemma upward_shift (hs : T.s = -1) {z : Patch 1 1} (hz : 1 < (T.band z).2) :
    (T.downward.symm (T.band z).1,(T.band z).2) = T.band (shift z) := by
  rw [T.band_eq,T.band_eq]
  dsimp only
  rw [T.upward_inside,hs,neg_one_mul]
  change (T.Z.map (Curve.rotate _ _,_),_) = (T.Z.map (Spin.vector (Spin.phase z.1 *
    factor (Spin.plane z.2)),_),_)
  rw [factor_high (show 1 ≤ (Spin.plane z.2).im from hz.le),Curve.rotate,mul_comm (Spin.phase z.1),neg_one_mul]
  rfl

lemma travel_finish (hs : T.s = -1) {q : Y.Space × ℝ} (hl : 1 < q.2) (hu : q.2 < 3) :
    T.travel q = T.site.twisted.t.transfer (T.W.move (T.downward.symm q.1,q.2)) := by
  by_cases h : q.1 ∈ range T.Z.map
  · obtain ⟨z,rfl⟩ := (T.band_range _).mpr h
    have hz : z.2 ≠ 0 := by
      intro he
      norm_num [band_eq,he] at hl
    have hp : |(T.band (shift z)).2| ≤ 3 :=
      show |(T.band z).2| ≤ 3 by rw [abs_le];constructor <;> linarith
    rw [T.upward_shift hs hl,T.move_band _ hp,T.travel_shift hz]
  rw [T.upward_outside h]
  exact T.travel_off h

def motion (hs : T.s = -1) : T.Motion T.downward where
  go := T.travel
  localD := T.travel_local
  value := T.travel_value
  inj := T.travel_inj
  full := T.travel_full
  start := fun _ => T.travel_initial
  finish := fun _ => T.travel_finish hs

theorem twisted_motion (hs : T.s = -1) :
    ∃ D, T.Z.Dehn D (-1) ∧ Nonempty (T.Motion D) :=
  ⟨T.downward,T.downward_dehn,⟨T.motion hs⟩⟩

end TwoLink.External.FibreBody.Height.Horizontal
