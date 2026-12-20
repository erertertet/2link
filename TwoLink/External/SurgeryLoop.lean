module

public import TwoLink.External.SurgeryTransport
public import TwoLink.External.SurgeryCircleGroup

/-!
# A circle representing a given element up to conjugacy

Use the unit winding loop in the additive circle. A continuous loop
descends to its quotient, and its value on the winding generator is the
original fundamental group element with the specified base point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set FundamentalGroup
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {x : X}

theorem Kills.at_eq [PathConnectedSpace A] {P : Type} [Group P]
    (φ : FundamentalGroup X x →* P) (f : C(A,X)) {a : A} (ha : f a = x) :
    Kills φ f ↔ ∀ g, φ (mapOfEq f ha g) = 1 := by
  subst x
  have he (v : FundamentalGroup A a) :
      mapOfEq f (rfl : f a = f a) v = carry (Path.refl (f a)) (FundamentalGroup.map f a v) := by
    rw [mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    suffices h : (carry (Path.refl (f a)) (FundamentalGroup.map f a v)).toPath =
        (FundamentalGroup.map f a v).toPath from (congrArg fromPath h).symm
    rw [carry_path,← Path.Homotopic.Quotient.mk_symm,Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
  simp only [he]
  exact ⟨fun h => h a _,fun h => Kills.of_point a _ h⟩

namespace Winding

abbrev C₁ := AddCircle (1:ℝ)
abbrev base : C₁ := ↑(0:ℝ)
abbrev loop : Path base base := AddCircle.zsmulLoop 1 0 1
abbrev gen : FundamentalGroup C₁ base := fromPath (pathClass loop)

def circle : C₁ ≃ₜ Sphere 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z =>
      by
        change z ∈ Metric.sphere (0:ℂ) 1 ↔
          Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
        simp)

lemma gen_power (g : FundamentalGroup C₁ base) :
    g = gen ^ AddCircle.windingNumber g := by
  apply (AddCircle.windingNumberIso base).injective
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow,show ((AddCircle.windingNumberIso base) gen).toAdd = (1 : ℤ) from
    AddCircle.windingNumber_zsmulLoop 0 1,smul_eq_mul,mul_one]
  rfl

variable (p : Path x x)

def descend : C(C₁,X) :=
  ⟨AddCircle.liftIco 1 0 p.extend,AddCircle.liftIco_zero_continuous
    (by simp) p.extend.continuous.continuousOn⟩

theorem at_base : descend p base = x := by
  change AddCircle.liftIco 1 0 p.extend ↑(0:ℝ) = x
  rw [AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr zero_lt_one)]
  simp

theorem on_loop (t : I) : descend p (loop t) = p t := by
  by_cases ht : t = 1
  · rw [ht,Path.target,Path.target,at_base]
  have h : t.val < 1 := t.property.2.lt_of_ne (fun h => ht (Subtype.ext h))
  change AddCircle.liftIco 1 0 p.extend (AddCircle.zsmulLoop 1 0 1 t) = _
  rw [AddCircle.zsmulLoop_apply,one_smul,mul_one,AddCircle.coe_zero,add_zero,
    AddCircle.liftIco_zero_coe_apply ⟨t.property.1,h⟩,p.extend_apply t.property]

theorem recover : mapOfEq (descend p) (at_base p) gen = fromPath (pathClass p) := by
  rw [mapOfEq_apply]
  change fromPath (((pathClass loop).map (descend p)).cast (at_base p).symm
    (at_base p).symm) = _
  rw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_cast,
    show (loop.map (descend p).continuous).cast (at_base p).symm (at_base p).symm = p from
      Path.ext (funext (on_loop p))]

theorem kills_descend {P : Type} [Group P] (φ : FundamentalGroup X x →* P) :
    Kills φ (descend p) ↔ φ (fromPath (pathClass p)) = 1 := by
  rw [Kills.at_eq φ (descend p) (at_base p)]
  constructor
  · intro h
    rw [← recover]
    exact h gen
  intro h g
  rw [gen_power g,map_zpow,map_zpow,recover,h,one_zpow]

end Winding

/-- A test for every representation of the old fundamental group. -/
def RepresentsLoop (f : C(Sphere 1,X)) (z : FundamentalGroup X x) : Prop :=
  ∀ {P : Type} [Group P] (φ : FundamentalGroup X x →* P), Kills φ f ↔ φ z = 1

theorem RepresentsLoop.homotopic {f g : C(Sphere 1,X)} {z : FundamentalGroup X x}
    (h : RepresentsLoop f z) (hg : g.Homotopic f) : RepresentsLoop g z := by
  intro P _ φ
  rw [← h φ]
  exact ⟨fun e => e.homotopic hg,fun e => e.homotopic hg.symm⟩

theorem represents_loop (z : FundamentalGroup X x) :
    ∃ f : C(Sphere 1,X), RepresentsLoop f z := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective z.toPath
  refine ⟨(Winding.descend p).comp Winding.circle.symm.toContinuousMap,?_⟩
  intro P _ φ
  rw [← show fromPath (pathClass p) = z from congrArg fromPath hp,← Winding.kills_descend]
  refine ⟨fun h => ?_,fun h => h.precomp _⟩
  have b := h.precomp Winding.circle.toContinuousMap
  have he : Winding.circle.symm.toContinuousMap.comp Winding.circle.toContinuousMap = .id _ :=
    ContinuousMap.ext fun _ => Winding.circle.symm_apply_apply _
  rwa [ContinuousMap.comp_assoc,he,ContinuousMap.comp_id] at b

end TwoLink.External.SurgerySpace
