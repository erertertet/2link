module

public import TwoLink.External.ConnectGerm

/-!
# Recovering disjoint regular levels from a modified marking

The inverse of an attached disk is used only at radii below one,
where it is unique. Local representatives at centers therefore
agree with the chosen coordinate on a neighborhood. At large
radii the open domains are restricted to the original collar.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Modification

open scoped Topology ContDiff
open Function Set Filter Metric MeridianAttach SurgerySpace

variable {m : ℕ} {L : TwoLink m} {M : Trace L} (R : M.Modification)
    {i j : Fin m} {w : E 5}

def coord (i : Fin m) (w : E 5) := invFun (disk M.a i) (R.f w)

lemma coord_eq {v : E 2} (hv : ‖v‖ < 1) (he : R.f w = disk M.a i v) :
    R.coord i w = v := by
  have hh : disk M.a i (R.coord i w) = R.f w := invFun_eq ⟨v,he.symm⟩
  exact (disk_unique M.a hv (he.symm.trans hh.symm)).2.symm

def valid (i : Fin m) : Set (E 5) :=
  {w | ContDiffAt ℝ ∞ (R.coord i) w ∧ ‖R.coord i w‖ < 1 ∧
    R.f w = disk M.a i (R.coord i w) ∧ (‖w‖ < 1 ∨ w ∈ (M.P i).U)}

lemma regular_germ (h : R.f w = center M.a i) :
    Surjective (fderiv ℝ (R.coord i) w) ∧
      ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ (R.coord i) z ∧ ‖R.coord i z‖ < 1 ∧
        R.f z = disk M.a i (R.coord i z) := by
  obtain ⟨g,hg,hs,hh⟩ := R.regular i w h
  have hc := hh.self_of_nhds.1.continuousAt
  have hn : ∀ᶠ z in 𝓝 w, ‖g z‖ < 1 :=
    hc.norm.eventually (gt_mem_nhds (by simp [hg]))
  have he : R.coord i =ᶠ[𝓝 w] g :=
    (hn.and hh).mono fun _ h => R.coord_eq h.1 h.2.2
  refine ⟨by rw [he.fderiv_eq]; exact hs,?_⟩
  filter_upwards [hh,hn,eventually_eventually_nhds.mpr he] with z hz hz' he'
  have hd := hz.1.congr_of_eventuallyEq (show R.coord i =ᶠ[𝓝 z] g from he')
  exact ⟨hd,he'.self_of_nhds.symm ▸ hz',by rw [he'.self_of_nhds];exact hz.2⟩

lemma center_valid (h : R.f w = center M.a i) : w ∈ interior (R.valid i) := by
  have ho : ∀ᶠ z in 𝓝 w, ‖z‖ < 1 ∨ z ∈ (M.P i).U := by
    rcases lt_or_ge ‖w‖ 1 with hw | hw
    · exact (continuousAt_id.norm.eventually (gt_mem_nhds hw)).mono fun _ h => Or.inl h
    have hh := (M.fibre i _).mpr ((R.outer _ (by linarith : 9/10 ≤ ‖w‖)).symm.trans h)
    exact ((M.P i).opened.eventually_mem hh.1).mono fun _ h => Or.inr h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(R.regular_germ h).2,ho] with z hz hu
  exact ⟨hz.1,hz.2.1,hz.2.2,hu⟩

lemma old_coord (hw : 9/10 ≤ ‖w‖) (hu : w ∈ (M.P i).U) :
    R.coord i w = (M.P i).g w :=
  R.coord_eq (M.small i _ hu) ((R.outer _ hw).trans (M.value i _ hu))

lemma old_valid (hw : 1 ≤ ‖w‖) (hu : w ∈ (M.P i).U) : w ∈ interior (R.valid i) := by
  have hn : ∀ᶠ z in 𝓝 w, 9/10 ≤ ‖z‖ := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds (by linarith :
      9/10 < ‖w‖))] with z hz
    exact le_of_lt hz
  have he : R.coord i =ᶠ[𝓝 w] (M.P i).g :=
    (hn.and ((M.P i).opened.eventually_mem hu)).mono fun _ h => R.old_coord h.1 h.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hn,(M.P i).opened.mem_nhds hu,eventually_eventually_nhds.mpr he] with z hz h h'
  have hd := ((M.P i).smooth.contDiffAt ((M.P i).opened.mem_nhds h)).congr_of_eventuallyEq
    (show R.coord i =ᶠ[𝓝 z] (M.P i).g from h')
  refine ⟨hd,?_,?_,Or.inr h⟩
  · rw [R.old_coord hz h]
    exact M.small _ _ h
  rw [R.old_coord hz h,R.outer z hz,M.value i _ h]

def level (i : Fin m) : RegularLevel (E 5) (E 2) (E 3) where
  dim := (M.P i).dim
  U := interior (R.valid i)
  g := R.coord i
  opened := isOpen_interior
  smooth := fun _ h => (interior_subset h).1.contDiffWithinAt
  regular w h hw := (R.regular_germ (i := i) (w := w) (by
    rw [(interior_subset h).2.2.1,hw];rfl)).1

lemma level_fibre (i : Fin m) (w : E 5) :
    w ∈ (R.level i).locus ↔ R.f w = center M.a i := by
  constructor
  · rintro ⟨h,he⟩
    exact (interior_subset h).2.2.1.trans (congrArg (disk M.a i) he)
  exact fun h => ⟨R.center_valid h,R.coord_eq (by simp : ‖(0:E 2)‖ < 1) h⟩

lemma level_small (h : w ∈ (R.level i).U) : ‖(R.level i).g w‖ < 1 :=
  (interior_subset h).2.1

lemma level_value (h : w ∈ (R.level i).U) : R.f w = disk M.a i ((R.level i).g w) :=
  (interior_subset h).2.2.1

lemma separated (hij : i ≠ j) : Disjoint (R.level i).U (R.level j).U := by
  refine disjoint_left.mpr fun w hi hj => ?_
  exact hij (disk_unique M.a (R.level_small hi) ((R.level_value hi).symm.trans
    (R.level_value hj))).1

lemma level_collar (hw : 1 ≤ ‖w‖) {v : E 2} (hv : ‖v‖ < 1) :
    w ∈ (R.level i).U ∧ (R.level i).g w = v ↔ ∃ p, unit w = M.T.tubeMap i (p,v) := by
  rw [← M.collar i w (by linarith) v hv]
  have he (h : w ∈ (M.P i).U) : (R.level i).g w = (M.P i).g w := R.old_coord (by linarith) h
  constructor
  · rintro ⟨h,hv⟩
    have hu : w ∈ (M.P i).U := (interior_subset h).2.2.2.resolve_left hw.not_gt
    exact ⟨hu,(he hu).symm.trans hv⟩
  exact fun h => ⟨R.old_valid hw h.1,(he h.1).trans h.2⟩

end TwoLink.External.Meridian.Trace.Modification
