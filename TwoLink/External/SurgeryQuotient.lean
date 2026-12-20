module

public import TwoLink.External.SurgeryAttach
public import TwoLink.External.FrameCircleOutside

/-!
# The quotient on fundamental groups induced by surgery

Under a codimension at least three hypothesis, both markings agree on
the punctured region, and the new group is the quotient of the old one
by the normal closure of the chosen circle. All maps use the same point
of the incoming boundary.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Function Set Topology FundamentalGroup

variable {X A B U : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace U] [T2Space X] {P : Type} [Group P] {p q : ℕ}

namespace Domain

variable {T : Tube X p q} (D : Domain T A B)

theorem quotient_kernel [PathConnectedSpace D.Punctured] (hp : 1 ≤ p) (hq : 2 ≤ q)
    (a : D.Punctured) (r : FundamentalGroup A (D.incl a) →* FundamentalGroup B (D.join a))
    (hr : r.comp (FundamentalGroup.map D.incl a) = FundamentalGroup.map D.join a)
    (hi : Surjective (FundamentalGroup.map D.incl a))
    (φ : FundamentalGroup A (D.incl a) →* P) :
    r.ker ≤ φ.ker ↔ Kills φ D.before.spine := by
  constructor
  · intro h
    have h' : Kills r D.before.spine := D.restrict hq a (ψ := MonoidHom.id _) hr
    exact fun d p g => h (h' d p g)
  intro h g hg
  obtain ⟨ψ,hψ⟩ := D.extend hp (by omega) a h
  obtain ⟨u,rfl⟩ := hi g
  rw [MonoidHom.mem_ker,← MonoidHom.comp_apply,hr] at hg
  rw [MonoidHom.mem_ker,← MonoidHom.comp_apply,hψ,MonoidHom.comp_apply,hg,map_one]

theorem quotient_group [T1Space A] [PathConnectedSpace A] (hp : 1 ≤ p) (hq : 2 ≤ q)
    {u : C(U,A)} {v : C(U,B)} (k : C(U,D.Punctured))
    (hu : D.incl.comp k = u) (hv : D.join.comp k = v) (x : U) :
    ∃ r : FundamentalGroup A (u x) →* FundamentalGroup B (v x),
      Surjective r ∧ r.comp (FundamentalGroup.map u x) = FundamentalGroup.map v x ∧
      ∀ {P : Type} [Group P] (φ : FundamentalGroup A (u x) →* P),
        r.ker ≤ φ.ker ↔ Kills φ D.before.spine := by
  subst u v
  have := D.before.exterior_connected D.incl_range D.incl_open hp (by omega)
  let l := MulEquiv.ofBijective _ (D.before.codim_group D.incl_range D.incl_open hp hq (k x))
  let r := (FundamentalGroup.map D.join (k x)).comp l.symm.toMonoidHom
  have hr : r.comp (FundamentalGroup.map D.incl (k x)) = FundamentalGroup.map D.join (k x) := by
    ext1 g
    exact congrArg (FundamentalGroup.map D.join (k x)) (l.symm_apply_apply g)
  refine ⟨r,(D.onto hp hq (k x)).comp l.symm.surjective,?_,fun φ =>
    D.quotient_kernel hp hq (k x) r hr l.surjective φ⟩
  ext1 g
  rcases g with ⟨⟨g⟩⟩
  exact DFunLike.congr_fun hr (FundamentalGroup.map k x (fromPath ⟦g⟧))

theorem circle_group [T1Space A] [PathConnectedSpace A] {T : Tube X 1 3} (D : Domain T A B)
    (u : C(U,A)) (v : C(U,B)) (h : ∀ z, D.src (u z) ∈ T.old)
    (e : ∀ z, T.transfer (D.src (u z)) = D.dst (v z)) (x : U)
    {z : FundamentalGroup A (u x)} (hz : RepresentsLoop D.before.spine z) :
    ∃ r : FundamentalGroup A (u x) →* FundamentalGroup B (v x),
      Surjective r ∧ r.comp (FundamentalGroup.map u x) = FundamentalGroup.map v x ∧
      r.ker = Subgroup.normalClosure {z} := by
  let l : C(U,D.Punctured) := ⟨fun w => ⟨u w,h w⟩,u.continuous.subtype_mk _⟩
  have he : D.join.comp l = v :=
    ContinuousMap.ext fun w => D.dst_emb.injective ((D.join_spec (l w)).trans (e w))
  obtain ⟨r,hr,hr',hk⟩ := D.quotient_group (u := u) le_rfl (by decide) l rfl he x
  refine ⟨r,hr,hr',le_antisymm ?_ ?_⟩
  · let N := Subgroup.normalClosure {z}
    have hm : QuotientGroup.mk' N z = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_singleton _))
    have hl := (hk (QuotientGroup.mk' N)).mpr ((hz _).mpr hm)
    rw [QuotientGroup.ker_mk'] at hl
    exact hl
  apply Subgroup.normalClosure_le_normal
  exact singleton_subset_iff.mpr ((hz r).mp ((hk r).mp le_rfl))

end Domain

end TwoLink.External.SurgerySpace
