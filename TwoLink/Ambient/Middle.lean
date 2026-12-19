module

public import TwoLink.Ambient.Represent
public import TwoLink.Ambient.Descent

/-!
# The middle-dimensional part of Proposition 4.1

This module applies the algebraic descent to the singular homology of
smooth cobordisms. The one-step input describes the two maps out of the
sphere complement and the effect on the exterior π₁. It does not assume
decrease, termination, or a relative product.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra Surgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m} {V : Cobordism X} {P : Type} [Group P]
    {x : L.Exterior} {φ : L.GroupAt x →* P} {μ : Fin m → L.GroupAt x}

namespace Cobordism

/-- The degree-two and degree-three consequences of Poincaré-Lefschetz
duality and the universal coefficient theorem for this marked cobordism. -/
structure Duality (V : Cobordism X) where
  finite : @Module.Finite ℤ (H₂ V.Space) _ _ (AddCommGroup.toIntModule _)
  form : H₂ X →+ H₂ X →+ ℤ
  meet : H 3 V.Space →+ H₂ V.Space →+ ℤ
  annihilator : ∀ a b, (∀ c d,
    push 2 V.incoming.endMap c + push 2 V.outgoing.endMap d = 0 → form a c - form b d = 0) →
    ∃ n : ℤ, n ≠ 0 ∧ n • (push 2 V.incoming.endMap a + push 2 V.outgoing.endMap b) = 0
  dual : ∀ l : H₂ V.Space →+ ℤ, (∀ a, l (push 2 V.incoming.endMap a) = 0) →
    (∀ b, l (push 2 V.outgoing.endMap b) = 0) → ∃ z, meet z = l

def Duality.stage (d : V.Duality) : Stage (H₂ X) where
  A := H₂ V.Space
  finite := d.finite
  K := H 3 V.Space
  f := push 2 V.mark
  left := push 2 V.incoming.endMap
  right := push 2 V.outgoing.endMap
  old := push_split 2 _ _ V.left
  new := push_split 2 _ _ V.right
  form := d.form
  meet := d.meet
  annihilator := d.annihilator
  dual := d.dual

def IsHEquivalence {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A,B)) : Prop :=
  ∃ r : C(B,A), ContinuousMap.Homotopic (r.comp i) (ContinuousMap.id A) ∧
    ContinuousMap.Homotopic (i.comp r) (ContinuousMap.id B)

def IsH (V : Cobordism X) : Prop :=
  IsHEquivalence V.incoming.endMap ∧ IsHEquivalence V.outgoing.endMap

/-- These are kept distinct. Duality and Whitehead give a homotopy
equivalence. The relative smooth product classification uses the marking. -/
structure EndTheory (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] : Prop where
  duality_whitehead : ∀ V : Cobordism X, Function.Bijective (push 2 V.incoming.endMap) →
    Function.Bijective (push 2 V.outgoing.endMap) → V.IsH
  relative_product : ∀ V : Cobordism X, V.IsH →
    push 2 V.incoming.endMap = push 2 V.outgoing.endMap → Nonempty V.Product

namespace Filling.Embedded

variable {F : V.Filling L} (s : F.Embedded)

abbrev Punctured := {p : V.Space // p ∉ Set.range (F.inclusion.comp s.map)}

def includeMap : C(s.Punctured,V.Space) := ⟨Subtype.val,continuous_subtypeVal⟩

def cls (o : Orientation₂) : H₂ V.Space := push 2 (F.inclusion.comp s.map) (o 1)

end Filling.Embedded

end Cobordism

/-- A state before putting the exterior marking on it. -/
structure Candidate (L : Link X m) where
  V : Cobordism X
  F : V.Filling L
  connected : PathConnectedSpace F.Outside
  framing : F.Framable

namespace Candidate

abbrev At (v : Candidate L) (x : L.Exterior) := FundamentalGroup v.F.Outside (v.F.bottom x)

/-- One local surgery in the exterior. The first map on H₂ is the actual
inclusion of the punctured cobordism. The other map is induced by its
identification with the complement of the belt sphere in the new cobordism. -/
structure Change (o : Orientation₂) (v w : Candidate L) (x : L.Exterior)
    (s : v.F.Embedded) (d : v.V.Duality) where
  other : C(s.Punctured,w.V.Space)
  homology : Cut (s.cls o) (H₂ s.Punctured) (H₂ w.V.Space)
  old_map : homology.p = push 2 s.includeMap
  new_map : homology.q = push 2 other
  relative : ∀ z, d.meet z (s.cls o) • homology.u = 0
  exterior : w.At x ≃* v.At x
  commutes : exterior.toMonoidHom.comp (FundamentalGroup.map w.F.bottom x) =
    FundamentalGroup.map v.F.bottom x

theorem Change.marked {o : Orientation₂} {v w : Candidate L} {s : v.F.Embedded}
    {d : v.V.Duality} (c : Change o v w x s d) (h : v.F.Marked φ) : w.F.Marked φ := by
  obtain ⟨e,he⟩ := h
  refine ⟨c.exterior.trans e,?_⟩
  change (e.toMonoidHom.comp c.exterior.toMonoidHom).comp _ = _
  rw [MonoidHom.comp_assoc,c.commutes,he]

end Candidate

/-- The hypotheses here concern a *single* embedded framed sphere.
They include persistence of the normal-bundle condition after the cut. -/
structure LocalGeometry (L : Link X m) (x : L.Exterior) where
  orientation : Orientation₂
  free : @Module.IsTorsionFree ℤ (H₂ X) _ _ (AddCommGroup.toIntModule _)
  duality : ∀ v : Candidate L, v.V.Duality
  handles : ∀ v : Candidate L, v.F.Handles x
  general : ∀ v : Candidate L, v.F.GeneralPosition
  replace : ∀ (v : Candidate L) (s : v.F.Embedded), Nonempty (Cobordism.Filling.Tube s) →
    (∃ y, ContinuousMap.Homotopic (v.V.mark.comp (v.F.inclusion.comp s.map))
      (ContinuousMap.const (Sphere 2) y)) →
    ∃ w, Nonempty (Candidate.Change orientation v w x s (duality v))

abbrev MarkedState (φ : L.GroupAt x →* P) := {v : Candidate L // v.F.Marked φ}

namespace LocalGeometry

variable (g : LocalGeometry L x)

def data (v : MarkedState φ) : Stage (H₂ X) := (g.duality v.val).stage

def move (v w : MarkedState φ) : Prop :=
  ∃ s : v.val.F.Embedded, Nonempty (Candidate.Change g.orientation v.val w.val x s (g.duality v.val))

theorem single [SimplyConnectedSpace X] (hopf : HopfKernel) (hur : HurewiczTwo)
    (t : Target μ φ) (hμ : AbelianBasis μ) :
    SingleSurgery (g.data (φ := φ)) g.move := by
  intro v a ha _
  let _ := v.val.connected
  obtain ⟨s,tube,he,hn⟩ := Cobordism.Filling.represent g.orientation hopf hur t hμ
    v.property (g.handles v.val) (g.general v.val) v.val.framing a ha
  obtain ⟨w,⟨c⟩⟩ := g.replace v.val s tube hn
  refine ⟨⟨w,c.marked v.property⟩,⟨s,⟨c⟩⟩,?_⟩
  change s.cls g.orientation = a at he
  subst a
  exact ⟨_,_,c.homology,c.relative⟩

include g in
/-- The complete integral correction and transport, given an initial
marked filling in a simply connected cobordism. -/
theorem correct [SimplyConnectedSpace X] (hopf : HopfKernel) (hur : HurewiczTwo)
    (ends : Cobordism.EndTheory X) (t : Target μ φ) (hμ : AbelianBasis μ)
    (initial : Nonempty (MarkedState φ)) : ∃ B : L.Balls, Realizes B.bottom φ := by
  let _ := g.free
  obtain ⟨v⟩ := initial
  obtain ⟨w,_,hl,hr,he⟩ := finish _ _ (g.single hopf hur t hμ) v
  have h := ends.duality_whitehead w.val.V hl hr
  obtain ⟨D⟩ := ends.relative_product _ h he
  exact ⟨D.balls w.val.F,D.marked _ w.property⟩

end LocalGeometry
end TwoLink.Ambient
