module

public import TwoLink.External.GPEnd

/-!
# General position for circles and two-spheres in a ball exterior

The union of the closed disks is compact. Pushing across both collars
and perturbing in the interior can therefore be done in its open
complement. The final homotopy lifts to the actual exterior, including
the prescribed endpoints.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold unitInterval
open Function Set Filter Metric Manifold Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
  {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X} (F : V.Filling L)

def clear : Set V.Y :=
  (⋃ i, F.disk i '' closedBall (0 : E 3) 1)ᶜ

lemma clear_open : IsOpen (clear F) := by
  let _ : T2Space V.Y := V.hausdorff
  have h : IsCompact (⋃ i, F.disk i '' closedBall (0 : E 3) 1) :=
    isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
      (fun x hx => (F.smooth i x hx).continuousAt.continuousWithinAt)
  exact h.isClosed.isOpen_compl

lemma outside_iff {y : V.Y} : y ∈ clear F ↔
    ∀ i, ∀ x ∈ closedBall (0 : E 3) 1, F.disk i x ≠ y := by
  constructor
  · exact fun h i x hx he => h (mem_iUnion.mpr ⟨i,x,hx,he⟩)
  · intro h hn
    obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp hn
    exact h i x hx he

variable {d : ℕ}

def forget (f : C(Sphere d,F.Outside)) : C(Sphere d,V.Y) :=
  ⟨fun x => (f x).val.val,continuous_subtypeVal.comp
    (continuous_subtypeVal.comp f.continuous)⟩

def lift (g : C(Sphere d,V.Y)) (h : ∀ x, g x ∈ V.region ∩ clear F) : C(Sphere d,F.Outside) where
  toFun x := ⟨⟨g x,(h x).1⟩,(outside_iff F).mp (h x).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact g.continuous.subtype_mk _

lemma lift_homotopy {f : C(Sphere d,F.Outside)} {g : C(Sphere d,V.Y)}
    (h : Deforms (Prod.snd ⁻¹' (V.region ∩ clear F)) (forget F f) g)
    (hg : ∀ x, g x ∈ V.region ∩ clear F) : f.Homotopic (lift F g hg) := by
  obtain ⟨H⟩ := h
  have hh (p : I × Sphere d) : H p ∈ V.region ∩ clear F := H.prop' p.1 p.2
  refine ⟨{
    toFun := fun p => ⟨⟨H p,(hh p).1⟩,(outside_iff F).mp (hh p).2⟩
    continuous_toFun := ?_
    map_zero_left := fun x => Subtype.ext (Subtype.ext (H.apply_zero x))
    map_one_left := fun x => Subtype.ext (Subtype.ext (H.apply_one x)) }⟩
  apply Continuous.subtype_mk
  exact H.continuous.subtype_mk _

/-- A circle or two-sphere in the complement admits a smooth embedded
representative in the interior, through maps avoiding every disk. -/
theorem outside_position (hdim : d ≤ 2) (f : C(Sphere d,F.Outside)) :
    ∃ g : C(Sphere d,F.Outside), g.Homotopic f ∧
      IsSmoothEmbedding (𝓡 d) (𝓡 5) ∞ (forget F g) ∧
      ∀ x, forget F g x ∈ interior V.region := by
  let _ : T2Space V.Y := V.hausdorff
  let _ : IsManifold (𝓡 5) ∞ V.Y := V.smooth
  let _ : SimplyConnectedSpace V.Space := V.simple
  let _ : Nonempty X := Nonempty.map V.mark inferInstance
  have hf (x : Sphere d) : forget F f x ∈ V.region ∩ clear F :=
    ⟨(f x).val.property,(outside_iff F).mpr (f x).property⟩
  have hb : frontier V.region ⊆ range V.incoming.c ∪ range V.outgoing.c := by
    rw [V.boundary]
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact Or.inl ⟨(x,0),rfl⟩
    · exact Or.inr ⟨(x,0),rfl⟩
  obtain ⟨g,hg,hg'⟩ := push_interior V.incoming V.outgoing hb (clear_open F) hf
  let Ω := (Prod.snd ⁻¹' (interior V.region ∩ clear F) : Set (Sphere d × V.Y))
  have ho : IsOpen Ω := (isOpen_interior.inter (clear_open F)).preimage continuous_snd
  obtain ⟨k,hk,he⟩ := general_position_of_le hdim ho (f := g) (fun x => hg' x)
  have hsub : Ω ⊆ Prod.snd ⁻¹' (V.region ∩ clear F) :=
    fun _ h => ⟨interior_subset h.1,h.2⟩
  have h := hg.trans (restrict_deformation hsub hk)
  have hv (x) : k x ∈ V.region ∩ clear F := endpoint h x
  exact ⟨lift F k hv,(lift_homotopy F h hv).symm,he,fun x => (endpoint hk x).1⟩

theorem circle_outside (f : C(Sphere 1,F.Outside)) :
    ∃ g : C(Sphere 1,F.Outside), g.Homotopic f ∧
      IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ (forget F g) ∧
      ∀ x, forget F g x ∈ interior V.region :=
  outside_position F (by decide) f

/-- The general position input to the construction of a surgery sphere
is unconditional. The resulting embedding and the homotopy both avoid
all the disks of the given filling. -/
theorem generalPosition : F.GeneralPosition := by
  intro f
  obtain ⟨g,hh,he,hi⟩ := outside_position F le_rfl f
  exact ⟨⟨g,he,hi⟩,hh⟩

end TwoLink.External.GP
