module

public import TwoLink.External.ConnectTube
public import TwoLink.External.ConnectThicken

/-!
# Straightening in a thinner tube

Use the transverse radius as the time in the relative homotopy.
The resulting map on the middle strip is unchanged near all
edges, agrees with the disk model in a smaller tube, and avoids
all the disk centers throughout.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc.Tube

open scoped Topology ContDiff unitInterval
open Set Function Metric Filter MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    {B : A.Arc} (T : B.Tube)

lemma value {z : Box} (hz : z ∈ T.e.source) (ht : 5/6 ≤ |z.1|) :
    M.f (T.e z) = disk M.a i (A.model z) := by
  obtain ⟨hu,he⟩ := (T.control z hz).2.2.2 ht
  rw [M.value i _ hu,he]

def point {r : ℝ} (x : Strip r) : Box := (x.1.val,x.2.val)

lemma strip_mem (x : Strip T.r) : point x ∈ T.e.source := by
  rw [T.source]
  exact ⟨⟨by change -5/4 < x.1.val;linarith [x.1.property.1],
    by change x.1.val < 5/4;linarith [x.1.property.2]⟩,x.2.property⟩

lemma strip_nonzero (x : Strip T.r) : A.model (point x) ≠ 0 := by
  unfold model
  rw [ne_eq,map_eq_zero_iff _ A.J.injective]
  exact fun h => (profile_pos x.1.property).ne' (congrArg Prod.fst h)

def before : C(Strip T.r,Off M.a) :=
  M.mapOff.comp ⟨(fun x => ⟨_,(T.control _ (T.strip_mem x)).2.2.1 x.1.property⟩),
    (T.e.continuousOn.comp_continuous (show Continuous (point (r := T.r)) by
      unfold point;fun_prop) T.strip_mem).subtype_mk _⟩

def after : C(Strip T.r,Off M.a) :=
  (liftDisk M.a i).comp ⟨fun x => ⟨_,T.strip_nonzero x⟩,
    (show Continuous (fun x : Strip T.r => A.model (point x)) by
      unfold model point profile;fun_prop).subtype_mk _⟩

theorem deform : T.before.HomotopicRel T.after (rim T.r) := by
  apply thicken T.pos
  · have hb : T.before.comp (axis T.pos) = B.mark := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change M.f (T.e (x.val,0)) = M.f (B.g x.val)
      rw [T.center _ ⟨by linarith [x.property.1],by linarith [x.property.2]⟩]
    have ha : T.after.comp (axis T.pos) = A.reference := rfl
    rw [hb,ha]
    exact B.relative
  exact fun x hx => Subtype.ext (T.value (T.strip_mem x) hx)

def phase (r : ℝ) (z : Cross) : I :=
  projIcc 0 1 zero_le_one (2 - 3*‖z‖/r)

lemma phase_outer {z : Cross} (hz : 2*T.r/3 ≤ ‖z‖) : phase T.r z = 0 := by
  have h : 2 - 3*‖z‖/T.r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ T.pos).mpr (by linarith))
  apply Subtype.ext
  simp [phase,projIcc,h]

lemma phase_inner {z : Cross} (hz : ‖z‖ ≤ T.r/3) : phase T.r z = 1 := by
  have h : 1 ≤ 2 - 3*‖z‖/T.r := by linarith [(div_le_iff₀ T.pos).mpr (by linarith :
    3*‖z‖ ≤ 1*T.r)]
  apply Subtype.ext
  simp [phase,projIcc,h]

structure Straight where
  f : C(Strip T.r,Off M.a)
  fixed : ∀ x : Strip T.r, 6/7 ≤ |x.1.val| ∨ 2*T.r/3 ≤ ‖x.2.val‖ → f x = T.before x
  exact_model : ∀ x : Strip T.r, ‖x.2.val‖ ≤ T.r/3 → f x = T.after x

theorem straight : Nonempty T.Straight := by
  obtain ⟨H⟩ := T.deform
  have hp : Continuous (fun x : Strip T.r => phase T.r x.2.val) :=
    continuous_projIcc.comp (by fun_prop)
  let f : C(Strip T.r,Off M.a) :=
    ⟨fun x => H (phase T.r x.2.val,x),H.continuous.comp (hp.prodMk continuous_id)⟩
  refine ⟨⟨f,fun x hx => ?_,fun x hx => ?_⟩⟩
  · change H (phase T.r x.2.val,x) = _
    rcases hx with h | h
    · exact H.eq_fst _ h
    rw [T.phase_outer h]
    exact H.map_zero_left _
  change H (phase T.r x.2.val,x) = _
  rw [T.phase_inner hx]
  exact H.map_one_left _

end TwoLink.External.Meridian.Trace.Ends.Arc.Tube
