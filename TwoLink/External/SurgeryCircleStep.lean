module

public import TwoLink.External.SurgeryQuotient

/-!
# Single circle surgery in the exterior

Perform the quotient operation geometrically at a prescribed element
of the fundamental group of the exterior. The collar parametrizations
make the induced homomorphism commute with the original bottom map.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Function Set Topology Ambient FrameTube.Product

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m k : ℕ} {L : Ambient.Link (Sphere 4) m} {V : Cobordism (Sphere 4)}

namespace Site

theorem simple_circle (D : Site V 1 3) : D.Simple := by
  have := V.simple
  exact (D.t.regionDomain D.inside).codim_simple le_rfl (by decide)

variable (D : Site V 1 3) (F : V.Filling L) (ha : D.Avoids F)

abbrev newFilling : (D.body D.simple_circle).Filling L := D.filling D.simple_circle F ha

theorem new_connected [PathConnectedSpace F.Outside] :
    PathConnectedSpace (D.newFilling F ha).Outside :=
  (D.outside D.simple_circle F ha).both_connected le_rfl (by decide)

theorem kill [PathConnectedSpace F.Outside] (x : L.Exterior)
    {z : FundamentalGroup F.Outside (F.bottom x)} {g : C(Sphere 1,F.Outside)}
    (hg : RepresentsLoop g z) (he : ∀ y, (g y).val.val = D.t.core y) :
    ∃ r : FundamentalGroup F.Outside (F.bottom x) →*
        FundamentalGroup (D.newFilling F ha).Outside ((D.newFilling F ha).bottom x),
      Surjective r ∧ r.comp (FundamentalGroup.map F.bottom x) =
        FundamentalGroup.map (D.newFilling F ha).bottom x ∧ r.ker = Subgroup.normalClosure {z} := by
  let U := D.outside D.simple_circle F ha
  have h : U.before.spine = g := ContinuousMap.ext fun y =>
    U.src_emb.injective ((U.before_spec (y,0)).trans (he y).symm)
  apply U.circle_group
  · exact fun y => D.t.frontier_old D.inside (incoming_frontier V y.val)
  · exact fun y => (D.left.zero y.val).symm
  · rwa [h]

end Site

theorem circle_step (F : V.Filling L) [PathConnectedSpace F.Outside]
    (R : StableOn (inside V.region) k) (x : L.Exterior)
    (z : FundamentalGroup F.Outside (F.bottom x)) :
    ∃ (W : Cobordism (Sphere 4)) (G : W.Filling L), PathConnectedSpace G.Outside ∧
      Nonempty (StableOn (inside W.region) (k+1)) ∧
      ∃ r : FundamentalGroup F.Outside (F.bottom x) →* FundamentalGroup G.Outside (G.bottom x),
        Surjective r ∧ r.comp (FundamentalGroup.map F.bottom x) = FundamentalGroup.map G.bottom x ∧
        r.ker = Subgroup.normalClosure {z} := by
  obtain ⟨f,hf⟩ := represents_loop z
  obtain ⟨D,ha,g,hh,he,hR⟩ := circle_outside F R f
  exact ⟨D.body D.simple_circle,D.newFilling F ha,D.new_connected F ha,hR,
    D.kill F ha x (hf.homotopic hh) he⟩

end TwoLink.External.SurgerySpace
