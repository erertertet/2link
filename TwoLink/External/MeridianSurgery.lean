module

public import TwoLink.External.MeridianReplacement

/-!
# Circle surgery on the meridian fibres

A tangential tube with a matching framing gives a new framed
cobordism. In the common chart the fibres are unchanged. In the
new chart the chosen fibre is exactly the equator times a disk.
The incoming and outgoing boundary conditions are retained.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State

open Set Manifold SurgerySpace FrameTube.Product Ambient

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m p q : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}

def replace (D : Site S.V p q) (R : D.t.Replacement S.f) (hs : D.Simple) {k : ℕ}
    (F : StableOn (inside (D.t.region S.V.region)) k) : M.State where
  V := D.body hs
  k := k
  frame := F
  f := R.extend
  incoming y := by
    change R.extend (D.left.dst.c _) = _
    rw [D.left.zero,R.frontier_eq D.inside (Site.incoming_frontier S.V y),S.incoming]
  outgoing y := by
    change R.extend (D.right.dst.c _) ∉ _
    rw [D.right.zero,R.frontier_eq D.inside (Site.outgoing_frontier S.V y)]
    exact S.outgoing y

def Compatible (S : M.State) (D : Site S.V 1 3) : Prop :=
  Matched (S.frame.along (f := D.t.map) (IsSmoothEmbedding.contMDiff D.smooth)
    (D.t.map_interior D.inside))

namespace Tangent

variable {D : Site S.V 1 3} (A : S.Tangent i D) (h : S.Compatible D)

def surgery : M.State :=
  replace (S := S) D A.changeMap D.simple_circle
    (D.t.stable_of_matched D.smooth D.inside S.frame h).some

lemma keep_iff (j : Fin m) (x : D.t.old) :
    D.t.keep x ∈ (A.surgery h).fibre j ↔ x.val ∈ S.fibre j := A.transfer_center j x

lemma transfer_iff (j : Fin m) {x : S.V.Y} (hx : x ∈ D.t.old) :
    D.t.transfer x ∈ (A.surgery h).fibre j ↔ x ∈ S.fibre j := by
  rw [D.t.transfer_eq hx]
  exact A.keep_iff h j _

lemma insert_iff (j : Fin m) (z : Patch 3 1) :
    D.t.insert z ∈ (A.surgery h).fibre j ↔ j = i ∧ A.b z.1.val = 0 := by
  change A.changeMap.extend _ = _ ↔ _
  rw [A.changeMap.insert]
  exact A.patch_center j z

theorem other {j : Fin m} (hne : j ≠ i) :
    (A.surgery h).fibre j = D.t.transfer '' S.fibre j := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    rcases D.t.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨x.val,(A.keep_iff h j x).mp hz,D.t.transfer_val x⟩
    exact (hne ((A.insert_iff h j x).mp hz).1).elim
  rintro ⟨x,hx,rfl⟩
  have ho : x ∈ D.t.old := by
    rintro ⟨u,rfl⟩
    exact hne ((A.map_center j (u,0)).mp hx).1
  exact (A.transfer_iff h j ho).mpr hx

theorem changed :
    (A.surgery h).fibre i =
      D.t.transfer '' (S.fibre i ∩ D.t.old) ∪ D.t.insert '' {z | A.b z.1.val = 0} := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    rcases D.t.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨x.val,⟨(A.keep_iff h i x).mp hz,x.property⟩,D.t.transfer_val x⟩
    exact .inr ⟨x,((A.insert_iff h i x).mp hz).2,rfl⟩
  rintro (⟨x,⟨hx,ho⟩,rfl⟩|⟨x,hx,rfl⟩)
  · exact (A.transfer_iff h i ho).mpr hx
  exact (A.insert_iff h i x).mpr ⟨rfl,hx⟩

end Tangent

end TwoLink.External.Meridian.Trace.State
