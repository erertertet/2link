module

public import TwoLink.External.FibreImmersion
public import TwoLink.External.FibreStable

/-!
# The surgered three-manifold in the new ambient cobordism

The two inclusions agree on the overlap by the polar identities.
For injectivity across the two charts, equality in the ambient space
forces the point of the equatorial patch into the overlap.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet.Lift

open Set Filter Function Manifold Ambient Topology Metric SurgerySpace PlanePair
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} {A : S.Sheet i B} {P : B.Site}
  (J : A.Lift P)

def incl : P.t.Result → J.D.t.Result :=
  OpenJoin.descend P.t.exchange (J.D.t.transfer ∘ A.e ∘ Subtype.val) (J.D.t.insert ∘ band)

lemma keep (x : P.t.old) : J.incl (P.t.keep x) = J.D.t.transfer (A.e x.val) := rfl

lemma transfer {x : B.X} (hx : x ∈ P.t.old) :
    J.incl (P.t.transfer x) = J.D.t.transfer (A.e x) := by
  rw [P.t.transfer_eq hx,J.keep]

lemma insert (z : Patch 1 1) : J.incl (P.t.insert z) = J.D.t.insert (band z) := by
  apply OpenJoin.descend_right
  intro x hx
  let q := P.t.coord.symm x.val
  have he : P.t.map q = x.val := P.t.coord_right (P.t.source.mp hx)
  have hn : q.2 ≠ 0 := hx.2.2
  have hq : (plane q).2 ≠ 0 := axis_ne.mpr hn
  change J.D.t.transfer (A.e x.val) = J.D.t.insert (band (SurgerySpace.flip q))
  rw [← he,← J.plane_eq]
  rw [J.D.t.transfer_map hq,polar_plane hn]

lemma keep_insert {x : P.t.old} (hx : x.val ∈ B.K) {z : Patch 1 1}
    (he : J.incl (P.t.keep x) = J.incl (P.t.insert z)) : P.t.keep x = P.t.insert z := by
  have ho := (J.old hx).mpr x.property
  rw [J.keep,J.insert,J.D.t.transfer_eq ho] at he
  obtain ⟨hn,hv⟩ := J.D.t.keep_eq_insert.mp he
  rw [polar_band,J.plane_eq] at hv
  exact P.t.keep_eq_insert.mpr ⟨hn,A.inj hx (P.mem _) hv⟩

lemma injective : InjOn J.incl P.result.K := by
  intro x hx y hy he
  rcases P.t.cover x with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases P.t.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
  · have hu := (P.keep_mem u).mp hx
    have hv := (P.keep_mem v).mp hy
    exact congrArg P.t.keep (Subtype.ext (A.inj hu hv
      (J.D.t.transfer_inj ((J.old hu).mpr u.property) ((J.old hv).mpr v.property) he)))
  · exact J.keep_insert ((P.keep_mem u).mp hx) he
  · exact (J.keep_insert ((P.keep_mem v).mp hy) he.symm).symm
  rw [J.insert,J.insert] at he
  exact congrArg P.t.insert (unpack_left.injective (J.D.t.insert_open.injective he))

lemma insert_germ (z : Patch 1 1) : ImmersionGerm (𝓡 3) (𝓡 5) J.incl (P.t.insert z) := by
  apply ImmersionGerm.of_chart (P.t.insert_local P.smooth rfl z)
  rw [show J.incl ∘ P.t.insert = J.D.t.insert ∘ band from funext J.insert]
  exact (ImmersionGerm.chart (J.D.t.insert_local J.D.smooth J.D.dim (band z))).compose
    (show ImmersionGerm (Model 1 1) (Model 3 1) band z from
      ⟨Eventually.of_forall band_smooth,band_deriv z⟩)

lemma transfer_germ {x : B.X} (hx : x ∈ B.K) (ho : x ∈ P.t.old) :
    ImmersionGerm (𝓡 3) (𝓡 5) J.incl (P.t.transfer x) := by
  have ha : ImmersionGerm (𝓡 3) (𝓡 5) A.e x := ⟨A.smooth x hx,A.immersion x hx⟩
  have hd := ImmersionGerm.chart (J.D.t.transfer_local J.D.smooth J.D.dim ((J.old hx).mpr ho))
  apply ImmersionGerm.of_chart (P.t.transfer_local P.smooth rfl ho)
  apply (hd.compose ha).congr
  filter_upwards [P.t.old.isOpen.mem_nhds ho] with y hy
  exact J.transfer hy

lemma germ {x : P.t.Result} (hx : x ∈ P.result.K) :
    ImmersionGerm (𝓡 3) (𝓡 5) J.incl x := by
  rcases P.t.cover x with ⟨u,rfl⟩|⟨q,rfl⟩
  · rw [← P.t.transfer_val u]
    exact J.transfer_germ ((P.keep_mem u).mp hx) u.property
  exact J.insert_germ q

lemma interior : MapsTo J.incl (_root_.interior P.result.K)
    (_root_.interior (J.D.t.region S.V.region)) := by
  intro z hz
  rcases P.t.cover z with ⟨x,rfl⟩|⟨q,rfl⟩
  · have hx := (P.keep_int x).mp hz
    rw [J.keep]
    exact (J.D.t.transfer_interior J.D.inside
      ((J.old (interior_subset hx)).mpr x.property)).mpr (A.interior hx)
  rw [J.insert]
  exact J.D.t.insert_interior _

end TwoLink.External.Meridian.Trace.State.Sheet.Lift
