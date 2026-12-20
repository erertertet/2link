module

public import TwoLink.External.FibreLift
public import TwoLink.External.SpinSite
public import TwoLink.External.SpinFibre

/-!
# The two compatible choices in a tangential surgery

The choice of framing rotates the two directions tangent to the
three-manifold. Thus the meridian formula survives the change, and
the angular chart of the solid torus undergoes exactly the same turn.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet

open Filter Set Function Manifold Ambient Topology Metric SurgerySpace PlanePair MeridianAttach
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} {A : S.Sheet i B} {P : B.Site}

structure Lift (A : S.Sheet i B) (P : B.Site) where
  D : Site S.V 1 3
  r : ℝ
  pos : 0 < r
  plane_eq : ∀ z : Patch 1 1, D.t.map (plane z) = A.e (P.t.map z)
  value : ∀ z : Patch 1 3, S.f (D.t.map z) = disk M.a i (squeeze r (PlanePair.normal z.2))

def Product.lift (Q : A.Product (closure (range P.t.map))) : A.Lift P :=
  ⟨ambientSite P Q,Q.r,Q.pos,ambient_plane P Q,ambient_meridian P Q⟩

theorem lift (A : S.Sheet i B) (h : S.Regular) (P : B.Site) : Nonempty (A.Lift P) :=
  ⟨(A.at_site h P).some.lift⟩

namespace Lift

variable (J : A.Lift P)

def turn : A.Lift P.twisted where
  D := J.D.twisted pack.symm
  r := J.r
  pos := J.pos
  plane_eq z := by
    have he : pack.symm (axis z.2) = (z.2,0) := pack.symm_apply_apply _
    rw [plane,J.D.twisted_map,he]
    exact J.plane_eq (z.1,Spin.rotation z.1 z.2)
  value z := by
    obtain ⟨x,v⟩ := z
    rw [J.D.twisted_map,J.value]
    change disk M.a i (squeeze J.r (PlanePair.normal
      (pack (Spin.rotation x (pack.symm v).1,(pack.symm v).2)))) = _
    rw [snd]
    rfl

def tangent : S.Tangent i J.D where
  b := PlanePair.normal
  φ := ⟨_,(squeeze_smooth J.r).continuous.comp PlanePair.normal.continuous⟩
  zero v := by
    change squeeze J.r (PlanePair.normal v) = 0 ↔ _
    have hl : LeftInverse (squeeze J.r).symm (squeeze J.r) := squeeze_left J.r
    exact ⟨fun h => hl.injective (h.trans (PlanePair.squeeze_zero J.r).symm),
      fun h => (congrArg (squeeze J.r) h).trans (PlanePair.squeeze_zero J.r)⟩
  value := J.value

lemma core (x : Sphere 1) : J.D.t.core x = A.e (P.t.core x) := by
  simpa [Tube.core,plane] using J.plane_eq (x,0)

lemma old {x : B.X} (hx : x ∈ B.K) : A.e x ∈ J.D.t.old ↔ x ∈ P.t.old := by
  constructor
  · rintro h ⟨u,rfl⟩
    exact h ⟨u,J.core u⟩
  rintro h ⟨u,hu⟩
  rw [J.core] at hu
  exact h ⟨u,A.inj (P.mem (u,0)) hx hu⟩

lemma old_other {j : Fin m} (hj : j ≠ i) {z : S.V.Y} (hz : z ∈ S.fibre j) :
    z ∈ J.D.t.old := by
  rintro ⟨x,rfl⟩
  exact hj ((J.tangent.map_center j (x,0)).mp hz).1

lemma twist_compatible : S.Compatible J.D ∨ S.Compatible J.turn.D :=
  S.compatible_or_twisted J.D pack.symm

end Lift

def Admissible (A : S.Sheet i B) (P : B.Site) : Prop :=
  ∃ J : A.Lift P, S.Compatible J.D

theorem admissible_or_twisted (A : S.Sheet i B) (h : S.Regular) (P : B.Site) :
    A.Admissible P ∨ A.Admissible P.twisted := by
  obtain ⟨J⟩ := A.lift h P
  exact J.twist_compatible.imp (fun k => ⟨J,k⟩) (fun k => ⟨J.turn,k⟩)

end TwoLink.External.Meridian.Trace.State.Sheet
