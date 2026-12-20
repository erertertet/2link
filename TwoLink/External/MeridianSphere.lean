module

public import TwoLink.External.MeridianStraight
public import TwoLink.External.MeridianAttach

/-!
# The map from the four-sphere to the space with meridian discs

The map uses the original normal coordinates throughout each unit tube.
It meets the centre of a cell precisely on the corresponding component.
After retracting the punctured target, the map on the complement is
homotopic to the classifying map of the prime projection.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Topology SurgerySpace MeridianAttach
open scoped unitInterval

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}

namespace Classifier

variable (D : Classifier T x)

structure Boundary where
  f : C(Sphere 4,Y D.a)
  tube : ∀ i p (z : E 2), ‖z‖ < 2 → f (T.tubeMap i (p,z)) = disk D.a i z
  outer : ∀ y ∈ outside T 1, f y ∈ range (base D.a)
  off : ∀ y : L.Complement, f y.val ∉ range (center D.a)
  homotopy : ∃ g : C(L.Complement,PrimeBase x), g.Homotopic D.c ∧
    ∀ y : L.Complement, retract D.a ⟨f y.val,off y⟩ = g y

lemma small_eq (g : C(L.Complement,PrimeBase x))
    (hg : ∀ i q, ‖(polar q).2‖ ≤ 2 → g (punctured T i q) = D.a i q.2)
    (y : L.Complement) (i : Fin m) (p : Sphere 2) {z : E 2}
    (h : y.val = T.tubeMap i (p,z)) (hz : ‖z‖ < 2) :
    g y = D.a i (unit z) := by
  have hn : z ≠ 0 := (T.off_link _ _).mp (h ▸ y.property)
  have he := polar_coords (p,z) hn
  have hy : y = punctured T i (coords (p,z) hn) :=
    Subtype.ext (h.trans (congrArg (T.tubeMap i) he.symm))
  rw [hy]
  exact hg i (coords (p,z) hn) (by rw [he];exact hz.le)

theorem boundary : Nonempty D.Boundary := by
  obtain ⟨g,hh,hg⟩ := D.straighten
  let out : C(↥(outside T 1),L.Complement) :=
    ⟨fun y => ⟨_,out_off T zero_le_one y.property⟩,continuous_subtypeVal.subtype_mk _⟩
  let A := (base D.a).comp (g.comp out)
  let B (i : Fin m) : C(Small,Y D.a) :=
    ⟨fun p => disk D.a i p.2.val,(disk D.a i).continuous.comp continuous_snd.subtypeVal⟩
  have agree (a : outside T 1) (i : Fin m) (b : Small) (e : a.val = small T i b) :
      A a = B i b := by
    have ho : 1 < ‖b.2.val‖ := (out_iff T 1 i (b.1,b.2.val)).mp
      (show small T i b ∈ outside T 1 from e ▸ a.property)
    have hb : ‖b.2.val‖ < 2 := by simpa only [mem_ball,dist_zero_right] using b.2.property
    change base D.a (g (out a)) = disk D.a i b.2.val
    rw [D.small_eq g hg _ i b.1 e hb,disk_outer _ _ ho.le]
  obtain ⟨f,hf,hb⟩ := paste Subtype.val (small T) (open_outside T 1).isOpenEmbedding_subtypeVal
    (small_open T) (fun i j p q => disjoint T i j (p.1,p.2.val) (q.1,q.2.val))
    (small_cover T) A B agree
  have hoff (y : L.Complement) : f y.val ∉ range (center D.a) := by
    rcases small_cover T y.val with ⟨p,hp⟩ | ⟨i,b,he⟩
    · rw [← hp,hf]
      exact base_off _ _
    have hz : b.2.val ≠ 0 := (T.off_link _ _).mp (he ▸ y.property)
    rw [← he,hb]
    exact disk_off _ _ hz
  refine ⟨⟨f,fun i p z hz => hb i (p,⟨z,by simpa⟩),?_,hoff,g,hh,?_⟩⟩
  · intro y hy
    exact ⟨g (out ⟨y,hy⟩),(hf ⟨y,hy⟩).symm⟩
  intro y
  change project D.a (f y.val) = g y
  rcases small_cover T y.val with ⟨p,hp⟩ | ⟨i,b,he⟩
  · rw [← hp,hf]
    exact congrArg g (show out p = y from Subtype.ext hp)
  have hz : ‖b.2.val‖ < 2 := by simpa only [mem_ball,dist_zero_right] using b.2.property
  have he' := D.small_eq g hg y i b.1 he.symm hz
  rw [← he,hb,he']
  exact project_disk _ _ _

namespace Boundary

variable {D} (F : D.Boundary)

theorem disc_iff (y : Sphere 4) (i : Fin m) {z : E 2} (hz : ‖z‖ < 1) :
    F.f y = disk D.a i z ↔ ∃ p, y = T.tubeMap i (p,z) := by
  refine ⟨fun h => ?_,fun ⟨p,hp⟩ => hp ▸ F.tube i p z (by linarith)⟩
  rcases small_cover T y with ⟨p,rfl⟩ | ⟨j,⟨s,b⟩,rfl⟩
  · obtain ⟨u,hu⟩ := F.outer _ p.property
    exact (disk_ne_base _ _ hz u (h.symm.trans hu.symm)).elim
  have he := F.tube j s b.val (by simpa only [mem_ball,dist_zero_right] using b.property)
  obtain ⟨rfl,rfl⟩ := disk_unique D.a hz (h.symm.trans he)
  exact ⟨s,rfl⟩

theorem centre_iff (y : Sphere 4) (i : Fin m) :
    F.f y = center D.a i ↔ y ∈ range (L.component i) := by
  rw [MeridianAttach.center,F.disc_iff y i (by simp : ‖(0:E 2)‖ < 1)]
  have he (p : Sphere 2) : T.tubeMap i (p,0) = L.component i p := T.zero i p
  simp only [he,mem_range,eq_comm]

end Boundary
end Classifier
end TwoLink.External.Meridian
