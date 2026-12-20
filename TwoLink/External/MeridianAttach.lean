module

public import TwoLink.External.SurgeryPolar

/-!
# Attaching finitely many meridian disks

Use one point for each old base point and one point for each open
disk coordinate. The final topology uses the base map and the full
disk maps, which are extended by radial projection beyond the unit
circle. This description permits arbitrary continuous attaching loops
and requires no separation hypothesis on the base.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Metric Topology Function SurgerySpace
open scoped Classical

variable {B : Type} [TopologicalSpace B] {m : ℕ} (a : Fin m → C(Sphere 1,B))

abbrev Plane := E 2
abbrev Interior := ↥(ball (0 : Plane) 1)

inductive Y (a : Fin m → C(Sphere 1,B)) where
  | old : B → Y a
  | cell : Fin m → Interior → Y a

def point (i : Fin m) (z : Plane) : Y a :=
  if hz : ‖z‖ < 1 then .cell i ⟨z,by rwa [mem_ball,dist_zero_right]⟩
  else .old (a i (unit z))

abbrev Source (B : Type) (m : ℕ) := B ⊕ (Σ _ : Fin m, Plane)

def quotient : Source B m → Y a :=
  Sum.elim Y.old (fun p => point a p.1 p.2)

instance : TopologicalSpace (Y a) := TopologicalSpace.coinduced (quotient a) inferInstance

theorem quotient_map : IsQuotientMap (quotient a) := by
  refine ⟨⟨rfl⟩,fun y => ?_⟩
  cases y with
  | old b => exact ⟨Sum.inl b,rfl⟩
  | cell i z =>
    refine ⟨Sum.inr ⟨i,z.val⟩,?_⟩
    change point a i z.val = _
    rw [point,dite_eq_left (show ‖z.val‖ < 1 by simpa only [mem_ball,dist_zero_right] using z.property)]

def base : C(B,Y a) := ⟨Y.old,(quotient_map a).continuous.comp continuous_inl⟩

def disk (i : Fin m) : C(Plane,Y a) :=
  ⟨point a i,(quotient_map a).continuous.comp (continuous_inr.comp (continuous_sigmaMk (i := i)))⟩

theorem open_iff {U : Set (Y a)} :
    IsOpen U ↔ IsOpen (base a ⁻¹' U) ∧ ∀ i, IsOpen (disk a i ⁻¹' U) := by
  change IsOpen (quotient a ⁻¹' U) ↔ _
  rw [isOpen_sum_iff,isOpen_sigma_iff]
  rfl

theorem closed_iff {U : Set (Y a)} :
    IsClosed U ↔ IsClosed (base a ⁻¹' U) ∧ ∀ i, IsClosed (disk a i ⁻¹' U) := by
  rw [← isOpen_compl_iff,open_iff]
  simp only [preimage_compl,isOpen_compl_iff]

theorem base_inj : Injective (base a) := fun _ _ he => Y.old.inj he

lemma disk_inner (i : Fin m) {z : Plane} (hz : ‖z‖ < 1) :
    disk a i z = .cell i ⟨z,by rwa [mem_ball,dist_zero_right]⟩ :=
  dite_eq_left hz

theorem disk_outer (i : Fin m) {z : Plane} (hz : 1 ≤ ‖z‖) :
    disk a i z = base a (a i (unit z)) := dite_eq_right hz.not_gt

theorem disk_rim (i : Fin m) (u : Sphere 1) : disk a i u.val = base a (a i u) := by
  rw [disk_outer a i (norm_eq_of_mem_sphere u).ge]
  exact congrArg (fun w => base a (a i w)) (by simpa using unit_smul u zero_lt_one)

theorem disk_ne_base (i : Fin m) {z : Plane} (hz : ‖z‖ < 1) (b : B) :
    disk a i z ≠ base a b := by
  rw [disk_inner a i hz]
  intro h
  cases h

theorem disk_inj {i j : Fin m} {z w : Plane} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (he : disk a i z = disk a j w) : i = j ∧ z = w := by
  rw [disk_inner a i hz,disk_inner a j hw] at he
  exact (Y.cell.inj he).imp_right (congrArg Subtype.val)

lemma disk_unique {i j : Fin m} {z w : Plane} (hz : ‖z‖ < 1)
    (he : disk a i z = disk a j w) : i = j ∧ z = w := by
  rcases lt_or_ge ‖w‖ 1 with hw|hw
  · exact disk_inj a hz hw he
  · rw [disk_outer a j hw] at he
    exact (disk_ne_base a i hz _ he).elim

def inside (i : Fin m) : C(Interior,Y a) :=
  ⟨fun x => disk a i x.val,(disk a i).continuous.comp continuous_subtypeVal⟩

lemma inside_eq (i : Fin m) (x : Interior) : inside a i x = .cell i x :=
  disk_inner a i (by simpa only [mem_ball,dist_zero_right] using x.property)

theorem cover (y : Y a) : y ∈ range (base a) ∨ ∃ i, y ∈ range (inside a i) := by
  cases y with
  | old b => exact Or.inl ⟨b,rfl⟩
  | cell i x => exact Or.inr ⟨i,x,inside_eq a i x⟩

private theorem image_iff (i : Fin m) (S : Set Plane) (h : ∀ z ∈ S, ‖z‖ < 1)
    (j : Fin m) (w : Plane) :
    disk a j w ∈ disk a i '' S ↔ i = j ∧ w ∈ S := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨rfl,rfl⟩ := disk_unique a (h z hz) he
    exact ⟨rfl,hz⟩
  · rintro ⟨rfl,hw⟩
    exact mem_image_of_mem _ hw

theorem disk_image (i : Fin m) (S : Set Plane) (h : ∀ z ∈ S, ‖z‖ < 1) :
    (IsOpen S → IsOpen (disk a i '' S)) ∧ (IsClosed S → IsClosed (disk a i '' S)) := by
  have hb : base a ⁻¹' (disk a i '' S) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨z,hz,he⟩
    exact disk_ne_base a i (h z hz) x he
  have hd (j : Fin m) :
      disk a j ⁻¹' (disk a i '' S) = if i = j then S else ∅ := by
    ext z
    rw [mem_preimage,image_iff a i S h]
    by_cases he : i = j <;> simp [he]
  constructor
  · intro ho
    rw [open_iff,hb]
    exact ⟨isOpen_empty,fun j => by rw [hd]; split <;> first | exact ho | exact isOpen_empty⟩
  · intro hc
    rw [closed_iff,hb]
    exact ⟨isClosed_empty,fun j => by rw [hd]; split <;> first | exact hc | exact isClosed_empty⟩

theorem disk_closed (i : Fin m) {r : ℝ} (hr : r < 1) :
    IsClosed (disk a i '' closedBall 0 r) :=
  (disk_image a i _ (fun z hz => lt_of_le_of_lt (by
    simpa only [mem_closedBall,dist_zero_right] using hz) hr)).2 isClosed_closedBall

theorem inside_open (i : Fin m) : IsOpenEmbedding (inside a i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (inside a i).continuous ?_ ?_
  · intro x y he
    rw [inside_eq,inside_eq] at he
    exact (Y.cell.inj he).2
  · intro S hs
    rw [show ⇑(inside a i) = disk a i ∘ (Subtype.val : Interior → Plane) from rfl,image_comp]
    apply (disk_image a i _ ?_).1 (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap S hs)
    rintro _ ⟨z,_,rfl⟩
    simpa only [mem_ball,dist_zero_right] using z.property


def center (i : Fin m) := disk a i 0

theorem center_closed (i : Fin m) : IsClosed ({center a i} : Set (Y a)) := by
  simpa [center] using disk_closed a i (r := 0) zero_lt_one

theorem center_inj : Injective (center a) :=
  fun _ _ h => (disk_inj a (by simp) (by simp) h).1

theorem base_off (b : B) : base a b ∉ range (center a) :=
  fun ⟨i,h⟩ => disk_ne_base a i (by simp) b h

theorem disk_off (i : Fin m) {z : Plane} (hz : z ≠ 0) : disk a i z ∉ range (center a) :=
  fun ⟨_,h⟩ => hz (disk_unique a (by simp) h).2.symm

abbrev Off := ↥((range (center a))ᶜ : Set (Y a))

abbrev Punctured := ↥(({0} : Set Plane)ᶜ)

def liftBase : C(B,Off a) :=
  ⟨_,(base a).continuous.subtype_mk (base_off a)⟩

def liftDisk (i : Fin m) : C(Punctured,Off a) :=
  ⟨_,((disk a i).continuous.comp continuous_subtypeVal).subtype_mk
    (fun z => disk_off a i z.property)⟩

theorem cover_off (y : Off a) :
    y ∈ range (liftBase a) ∨ ∃ i, y ∈ range (liftDisk a i) := by
  rcases cover a y.val with ⟨b,hb⟩|⟨i,z,hz⟩
  · exact Or.inl ⟨b,Subtype.ext hb⟩
  right
  have hn : z.val ≠ 0 := by
    intro e
    exact y.property ⟨i,(congrArg (disk a i) e.symm).trans hz⟩
  exact ⟨i,⟨z.val,hn⟩,Subtype.ext hz⟩

theorem continuous_off {X : Type} [TopologicalSpace X] {f : Off a → X}
    (hb : Continuous (f ∘ liftBase a)) (hd : ∀ i, Continuous (f ∘ liftDisk a i)) :
    Continuous f := by
  rw [continuous_def]
  intro V hV
  let U := (Subtype.val : Off a → Y a) '' (f ⁻¹' V)
  have h (p : Off a) : p.val ∈ U ↔ f p ∈ V := Subtype.val_injective.mem_set_image
  have h₁ : base a ⁻¹' U = (f ∘ liftBase a) ⁻¹' V := Set.ext fun x => h (liftBase a x)
  have h₂ (i) : disk a i ⁻¹' U =
      (Subtype.val : Punctured → Plane) '' ((f ∘ liftDisk a i) ⁻¹' V) := by
    ext z
    constructor
    · intro hz
      have hn : z ≠ 0 := by
        rintro rfl
        obtain ⟨y,_,he⟩ := hz
        exact y.property ⟨i,he.symm⟩
      exact ⟨⟨z,hn⟩,(h (liftDisk a i ⟨z,hn⟩)).mp hz,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact (h (liftDisk a i q)).mpr hq
  have ho : IsOpen U := by
    rw [open_iff,h₁]
    refine ⟨hV.preimage hb,fun i => ?_⟩
    rw [h₂]
    exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage (hd i))
  rw [show f ⁻¹' V = Subtype.val ⁻¹' U from Set.ext fun x => (h x).symm]
  exact ho.preimage continuous_subtypeVal

def project : Y a → B
  | .old b => b
  | .cell i x => a i (unit x.val)

theorem project_disk (i : Fin m) (z : Plane) : project a (disk a i z) = a i (unit z) := by
  rcases lt_or_ge ‖z‖ 1 with h|h
  · rw [disk_inner a i h]
    rfl
  · rw [disk_outer a i h]
    rfl

def direction : C(Punctured,Sphere 1) where
  toFun z := unit z.val
  continuous_toFun :=
    continuous_iff_continuousAt.mpr fun z =>
      (unit_smooth (show z.val ≠ 0 from z.property)).continuousAt.comp continuous_subtypeVal.continuousAt

def retract : C(Off a,B) where
  toFun y := project a y.val
  continuous_toFun := by
    apply continuous_off a
    · exact continuous_id
    intro i
    exact ((a i).continuous.comp direction.continuous).congr
      (fun z => (project_disk a i z.val).symm)

theorem retract_base (b : B) : retract a ⟨_,base_off a b⟩ = b := rfl

theorem retract_disk (i : Fin m) {z : Plane} (hz : z ≠ 0) :
    retract a ⟨_,disk_off a i hz⟩ = a i (unit z) :=
  project_disk a i z

end TwoLink.External.MeridianAttach
