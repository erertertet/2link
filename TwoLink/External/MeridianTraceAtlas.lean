module

public import TwoLink.External.MeridianTraceTube
public import TwoLink.External.RegularCoordinates

/-!
# A common radius for the meridian coordinates

A compact subset of the attached space avoiding a disk center
also avoids a smaller closed disk. This uses closedness of the
inner disks and does not require the base to be Hausdorff.
Consequently, in the closed five-ball the full inverse image of
each sufficiently small disk belongs to its product tube.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold SurgerySpace MeridianAttach

variable {m : ℕ}

namespace MeridianAttach

variable {B : Type} [TopologicalSpace B] (a : Fin m → C(Sphere 1,B))

lemma avoid_center (i : Fin m) {K : Set (Y a)} (hk : IsCompact K) (h : center a i ∉ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E 2, ‖v‖ ≤ r → disk a i v ∉ K := by
  refine hk.induction_on (p := fun S => ∃ r : ℝ, 0 < r ∧
    ∀ v : E 2, ‖v‖ ≤ r → disk a i v ∉ S)
    ⟨1,one_pos,fun _ _ => notMem_empty _⟩ ?_ ?_ ?_
  · rintro S T hst ⟨r,hr,ha⟩
    exact ⟨r,hr,fun v hv hu => ha v hv (hst hu)⟩
  · rintro S T ⟨r,hr,ha⟩ ⟨s,hs,hb⟩
    exact ⟨min r s,lt_min hr hs,fun v hv hu =>
      hu.elim (ha v (le_min_iff.mp hv).1) (hb v (le_min_iff.mp hv).2)⟩
  intro x hx
  have he : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∉ disk a i '' closedBall 0 r := by
    by_cases hu : x ∈ disk a i '' closedBall 0 (1/2)
    · obtain ⟨v,hv,rfl⟩ := hu
      have hv' := mem_closedBall_zero_iff.mp hv
      have hn : v ≠ 0 := by rintro rfl; exact h hx
      refine ⟨‖v‖/2,half_pos (norm_pos_iff.mpr hn),by linarith,?_⟩
      rintro ⟨w,hw,he⟩
      obtain rfl := (disk_unique a (by linarith : ‖v‖ < 1) he.symm).2
      linarith [mem_closedBall_zero_iff.mp hw,norm_pos_iff.mpr hn]
    exact ⟨1/2,by norm_num,by norm_num,hu⟩
  obtain ⟨r,hr,hr',hn⟩ := he
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ((disk_closed a i hr').isOpen_compl.mem_nhds hn),
    r,hr,fun v hv hu => hu ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩⟩

end MeridianAttach

namespace Meridian.Trace

variable {L : TwoLink m} {M : Trace L} {i : Fin m}

lemma level_nonempty (M : Trace L) (i : Fin m) : Nonempty (M.P i).Space :=
  ⟨⟨_,(M.boundary i _).mpr ⟨pole 2,rfl⟩⟩⟩

namespace FramedTube

variable (T : M.FramedTube i)

abbrev target := T.toTube.target

lemma full_radius : ∃ r : ℝ, 0 < r ∧
    ∀ z : E 5, ‖z‖ ≤ 1 → ∀ v : E 2, ‖v‖ ≤ r → M.f z = disk M.a i v → z ∈ T.target := by
  let K := closedBall (0 : E 5) 1 ∩ T.targetᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right T.toTube.open_image.isClosed_compl
  have hn : center M.a i ∉ M.f '' K := by
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    have hl := (M.fibre i z).mpr he
    exact hz' (T.toTube.mem_target (T.covers ⟨z,hl⟩ ⟨hl,hz⟩))
  obtain ⟨r,hr,h⟩ := avoid_center M.a i (hk.image M.f.continuous) hn
  refine ⟨r,hr,fun z hz v hv he => ?_⟩
  by_contra hu
  exact h v hv ⟨z,⟨mem_closedBall_zero_iff.mpr hz,hu⟩,he⟩

def inv : E 5 → (M.P i).Space × E 2 :=
  letI := M.level_nonempty i
  T.toTube.inv

lemma inv_mem {z : E 5} (hz : z ∈ T.target) : T.inv z ∈ T.source :=
  letI := M.level_nonempty i
  T.toTube.inv_mem hz

lemma inv_right {z : E 5} (hz : z ∈ T.target) : T.map (T.inv z) = z :=
  letI := M.level_nonempty i
  T.toTube.inv_right hz

lemma inv_left {q : (M.P i).Space × E 2} (hq : q ∈ T.source) : T.inv (T.map q) = q :=
  letI := M.level_nonempty i
  T.toTube.inv_left hq

lemma inv_snd {z : E 5} (hz : z ∈ T.target) : (T.inv z).2 = (M.P i).g z :=
  letI := M.level_nonempty i
  T.toTube.inv_snd hz

lemma inv_smooth {z : E 5} (hz : z ∈ T.target) :
    ContMDiffAt (𝓡 5) (RegularLevel.prodModel (E 3) (E 2)) ∞ T.inv z :=
  letI := M.level_nonempty i
  T.toTube.inv_smooth hz

def coord : PartialDiffeomorph (RegularLevel.prodModel (E 3) (E 2)) (𝓡 5)
    ((M.P i).Space × E 2) (E 5) ∞ :=
  letI := M.level_nonempty i
  T.toTube.coord

lemma source_of_le {x : (M.P i).Space} {v : E 2} (hx : ‖x.val‖ ≤ 1) (hv : ‖v‖ < T.radius) :
    (x,v) ∈ T.source :=
  ⟨T.covers x ⟨x.property,mem_closedBall_zero_iff.mpr hx⟩,mem_ball_zero_iff.mpr hv⟩

lemma inv_zero {x : (M.P i).Space} (hx : ‖x.val‖ ≤ 1) : T.inv x.val = (x,0) :=
  letI := M.level_nonempty i
  T.toTube.inv_zero (T.covers x ⟨x.property,mem_closedBall_zero_iff.mpr hx⟩)

lemma value {q : (M.P i).Space × E 2} (hq : q ∈ T.source) :
    M.f (T.map q) = disk M.a i q.2 := by
  rw [M.value i _ (T.inside _ hq),T.proj _ hq]

lemma inv_norm_le {z : E 5} (hz : z ∈ T.target) {t : ℝ} (ht : 9/10 ≤ t) :
    ‖(T.inv z).1.val‖ ≤ t ↔ ‖z‖ ≤ t := by
  rw [← T.norm_le_iff (T.inv_mem hz) ht,T.inv_right hz]

lemma inv_norm_lt {z : E 5} (hz : z ∈ T.target) {t : ℝ} (ht : 9/10 ≤ t) :
    ‖(T.inv z).1.val‖ < t ↔ ‖z‖ < t := by
  rw [← T.norm_lt_iff (T.inv_mem hz) ht,T.inv_right hz]

end FramedTube

structure Atlas (M : Trace L) where
  T : ∀ i, M.FramedTube i
  radius : ℝ
  pos : 0 < radius
  lt_one : radius < 1
  fits : ∀ i, radius < (T i).radius
  full : ∀ i z, ‖z‖ ≤ 1 → ∀ v : E 2, ‖v‖ ≤ radius → M.f z = disk M.a i v → z ∈ (T i).target

theorem atlas (M : Trace L) : Nonempty M.Atlas := by
  let T (i : Fin m) := (M.framed_tube i).some
  choose r hr h using fun i => (T i).full_radius
  let a (i : Fin m) := min (r i) (T i).radius
  have hs (J : Finset (Fin m)) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i ∈ J, s < a i := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
    | @insert j J _ ih =>
      obtain ⟨s,hp,h₁,hj⟩ := ih
      have ha : 0 < a j := lt_min (hr j) (T j).pos
      refine ⟨min s (a j/2),lt_min hp (half_pos ha),(min_le_left _ _).trans_lt h₁,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hu
      · exact (min_le_right _ _).trans_lt (half_lt_self ha)
      exact (min_le_left _ _).trans_lt (hj _ hu)
  obtain ⟨s,hp,h₁,hs⟩ := hs Finset.univ
  have hb (i : Fin m) : s < r i ∧ s < (T i).radius := lt_min_iff.mp (hs i (Finset.mem_univ _))
  exact ⟨⟨T,s,hp,h₁,fun i => (hb i).2,
    fun i z hz v hv => h i z hz v (hv.trans (hb i).1.le)⟩⟩

namespace Atlas

variable (A : M.Atlas) {z : E 5} {v : E 2} {t : ℝ}

lemma source {x : (M.P i).Space} (hx : ‖x.val‖ ≤ 1) (hv : ‖v‖ ≤ A.radius) :
    (x,v) ∈ (A.T i).source :=
  (A.T i).source_of_le hx (hv.trans_lt (A.fits i))

lemma full_value (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ A.radius) (he : M.f z = disk M.a i v) :
    z ∈ (M.P i).U ∧ (M.P i).g z = v := by
  have hu := (A.T i).toTube.target_subset (A.full i z hz v hv he)
  exact ⟨hu,(disk_unique M.a (M.small i _ hu) ((M.value i _ hu).symm.trans he)).2⟩

lemma inv_value (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ A.radius) (he : M.f z = disk M.a i v) :
    ((A.T i).inv z).2 = v :=
  ((A.T i).inv_snd (A.full i z hz v hv he)).trans (A.full_value hz hv he).2

lemma inv_map (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ A.radius) (he : M.f z = disk M.a i v) :
    (A.T i).map (((A.T i).inv z).1,v) = z := by
  rw [← A.inv_value hz hv he,Prod.mk.eta]
  exact (A.T i).inv_right (A.full i z hz v hv he)

lemma full_iff (ht : 9/10 ≤ t) (ht' : t ≤ 1) (hv : ‖v‖ ≤ A.radius) :
    ‖z‖ ≤ t ∧ M.f z = disk M.a i v ↔
      ∃ x : (M.P i).Space, ‖x.val‖ ≤ t ∧ (A.T i).map (x,v) = z := by
  constructor
  · rintro ⟨hz,he⟩
    have hy := A.full i z (hz.trans ht') v hv he
    exact ⟨_,((A.T i).inv_norm_le hy ht).mpr hz,A.inv_map (hz.trans ht') hv he⟩
  rintro ⟨x,hx,rfl⟩
  have hq := A.source (hx.trans ht') hv
  exact ⟨((A.T i).norm_le_iff hq ht).mpr hx,(A.T i).value hq⟩

lemma full_iff_lt (ht : 9/10 ≤ t) (ht' : t ≤ 1) (hv : ‖v‖ ≤ A.radius) :
    ‖z‖ < t ∧ M.f z = disk M.a i v ↔
      ∃ x : (M.P i).Space, ‖x.val‖ < t ∧ (A.T i).map (x,v) = z := by
  constructor
  · rintro ⟨hz,he⟩
    have hy := A.full i z (hz.le.trans ht') v hv he
    exact ⟨_,((A.T i).inv_norm_lt hy ht).mpr hz,A.inv_map (hz.le.trans ht') hv he⟩
  rintro ⟨x,hx,rfl⟩
  have hq := A.source (hx.le.trans ht') hv
  exact ⟨((A.T i).norm_lt_iff hq ht).mpr hx,(A.T i).value hq⟩

lemma full_level (ht : 9/10 ≤ t) (ht' : t ≤ 1) (hv : ‖v‖ ≤ A.radius) :
    ‖z‖ ≤ t ∧ z ∈ (M.P i).U ∧ (M.P i).g z = v ↔
      ∃ x : (M.P i).Space, ‖x.val‖ ≤ t ∧ (A.T i).map (x,v) = z := by
  rw [← A.full_iff ht ht' hv]
  refine and_congr_right fun hz => ⟨?_,A.full_value (hz.trans ht') hv⟩
  rintro ⟨hu,rfl⟩
  exact M.value i z hu

lemma separated : Pairwise fun i j => Disjoint (A.T i).target (A.T j).target :=
  fun i j hij => (M.separated hij).mono (A.T i).toTube.target_subset (A.T j).toTube.target_subset

end Atlas

end Meridian.Trace
end TwoLink.External
