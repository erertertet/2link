module

public import TwoLink.External.ConnectReady
public import TwoLink.External.ConnectBridge

/-!
# Inserting the model one-handle into the marked ball

Use one quarter of the available transverse radius. The old marking
has already been straightened up to a third of that radius, so the
replacement is exact on an open neighborhood of its full support.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc.Tube

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach Connect Connect.Neck

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    {B : A.Arc} (T : B.Tube)

def radius := T.r/4

lemma radius_pos : 0 < T.radius := by unfold radius;linarith [T.pos]

def zone := window (T.r/3)
def block := T.e '' patch T.radius

lemma zone_open : IsOpen T.zone := isOpen_Ioo.prod isOpen_ball

lemma zone_source : T.zone ⊆ T.e.source := by
  rw [T.source]
  exact prod_mono Subset.rfl (ball_subset_ball (by linarith [T.pos]))

lemma patch_zone : patch T.radius ⊆ T.zone := by
  rintro ⟨t,v⟩ ⟨ht,hv⟩
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hv).trans_lt (by unfold radius;linarith [T.pos]))⟩

lemma patch_source : patch T.radius ⊆ T.e.source := T.patch_zone.trans T.zone_source

lemma block_compact : IsCompact T.block :=
  (patch_compact _).image_of_continuousOn (T.e.continuousOn.mono T.patch_source)

lemma block_small {w : E 5} (hw : w ∈ T.block) : ‖w‖ < 9/10 := by
  obtain ⟨z,hz,rfl⟩ := hw
  exact (T.control z (T.patch_source hz)).1

lemma zone_old (R : T.Ready) {z : Box} (hz : z ∈ T.zone) :
    R.f (T.e z) = disk M.a i (A.model z) :=
  R.standard _ (T.zone_source hz) (mem_ball_zero_iff.mp hz.2)

structure Change where
  ready : T.Ready
  f : C(E 5,Y M.a)
  fixed : ∀ w ∉ T.block, f w = ready.f w
  model : ∀ z ∈ T.zone, f (T.e z) = disk M.a i (replacement A.J T.radius z)

theorem change : Nonempty T.Change := by
  obtain ⟨R⟩ := T.prepare
  let g : C(T.zone,Y M.a) := ⟨fun z => disk M.a i (replacement A.J T.radius z.val),
    (disk M.a i).continuous.comp ((replacement_smooth A.J T.radius).continuous.comp
      continuous_subtypeVal)⟩
  have he (x : T.zone) (hx : x.val ∉ patch T.radius) : g x = R.f (T.e x.val) := by
    rw [T.zone_old R x.property]
    change disk M.a i (A.J (cut T.radius x.val)) = _
    rw [cut_outside T.radius_pos hx]
    rfl
  have hs : patch T.radius ⊆ interior T.zone := by rw [T.zone_open.interior_eq];exact T.patch_zone
  obtain ⟨f,hf,h⟩ := paste_chart T.e (patch_compact _) hs T.zone_source R.f g he
  exact ⟨⟨R,f,h,fun z hz => hf ⟨z,hz⟩⟩⟩

namespace Change

variable {T} (D : T.Change)

lemma outer {w : E 5} (hw : 9/10 ≤ ‖w‖) : D.f w = M.f w :=
  (D.fixed w (fun h => hw.not_gt (T.block_small h))).trans (D.ready.outer hw)

lemma zero_iff {z : Box} (hz : z ∈ T.zone) :
    D.f (T.e z) = MeridianAttach.center M.a i ↔ cut T.radius z = 0 := by
  rw [D.model _ hz]
  constructor
  · intro h
    have he := (disk_unique M.a (i := i) (z := 0) (by simp) h.symm).2
    exact A.J.injective (he.symm.trans (map_zero _).symm)
  intro h
  rw [replacement,h,map_zero]
  rfl

lemma other {j : Fin m} (hj : j ≠ i) (w : E 5) :
    D.f w = MeridianAttach.center M.a j ↔ w ∈ (M.P j).locus := by
  by_cases h : w ∈ T.block
  · obtain ⟨z,hz,rfl⟩ := h
    rw [D.model _ (T.patch_zone hz),D.ready.fibre,T.zone_old D.ready (T.patch_zone hz)]
    exact iff_of_false (fun he => hj (disk_unique M.a (i := j) (z := 0) (by simp) he.symm).1)
      (fun he => hj (disk_unique M.a (i := j) (z := 0) (by simp) he.symm).1)
  rw [D.fixed _ h,D.ready.fibre]

theorem bridge_eq : T.block ∩ D.f ⁻¹' {MeridianAttach.center M.a i} =
    T.e '' bridge T.radius := by
  ext w
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hw⟩
    exact ⟨z,⟨hz,(D.zero_iff (T.patch_zone hz)).mp hw⟩,rfl⟩
  rintro ⟨z,⟨hz,he⟩,rfl⟩
  exact ⟨⟨z,hz,rfl⟩,(D.zero_iff (T.patch_zone hz)).mpr he⟩

theorem block_connected : IsPathConnected (T.block ∩ D.f ⁻¹' {MeridianAttach.center M.a i}) := by
  rw [D.bridge_eq]
  exact (bridge_connected T.radius_pos).image'
    (T.e.continuousOn.mono (fun _ hz => T.patch_source hz.1))

end Change
end TwoLink.External.Meridian.Trace.Ends.Arc.Tube
