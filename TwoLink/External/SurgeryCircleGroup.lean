module

public import TwoLink.External.SurgeryDomain
public import TwoLink.External.SurgeryManifold
public import TwoLink.External.SingularSphere

/-!
# Puncturing a tube with a circle core

Restore the core in two steps. First restore all except one point,
so that the attaching patch and its intersection with the exterior
both have a contractible base. Finally restore the omitted point
using a Euclidean chart. This avoids a simply connectedness
requirement on the original core.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Topology Function

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {p q n : ℕ}
  {i : C(A,X)}

theorem chart_group [PathConnectedSpace X] (hi : IsOpenEmbedding i)
    {f : E (n+1) → X} (hf : IsOpenEmbedding f) (he : range i = {f 0}ᶜ)
    (hn : 2 ≤ n) (a : A) : Bijective (FundamentalGroup.map i a) := by
  have hc (x : X) : x ∈ range i ∨ x ∈ range f := by
    rw [he]
    by_cases h : x = f 0
    · exact Or.inr ⟨0,h.symm⟩
    exact Or.inl h
  have hw : range i ∩ range f = range (f ∘ (Subtype.val : Deleted n → E (n+1))) := by
    rw [he]
    ext x
    constructor
    · rintro ⟨h,u,rfl⟩
      exact ⟨⟨u,fun e => h (congrArg f (eq_of_mem_singleton e))⟩,rfl⟩
    rintro ⟨u,rfl⟩
    exact ⟨fun e => u.property (hf.injective (eq_of_mem_singleton e)),u.val,rfl⟩
  have hs : IsSimplyConnected (range i ∩ range f) := by
    rw [hw]
    have := deleted_simple hn
    exact simple_range (hf.isEmbedding.comp IsEmbedding.subtypeVal)
  have := PathCover.connected hi hf.isOpen_range hc hs.isPathConnected
  exact PathCover.bijective hi hf.isOpen_range hc hs (simple_range hf.isEmbedding) a

namespace Tube

variable (T : Tube X p q)

def pointChart : E (p+q+1) → X :=
  let e := ContinuousLinearEquiv.ofFinrankEq (rank (p := p) (q := q) rfl).symm
  T.map ∘ Prod.map (Subtype.val ∘ (Singular.SphereCharts.chart (pole p)).symm) id ∘ e

theorem pointChart_open : IsOpenEmbedding T.pointChart :=
  T.emb.comp (((isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (Singular.SphereCharts.chart (pole p)).symm.isOpenEmbedding).prodMap
    IsOpenEmbedding.id).comp
    (ContinuousLinearEquiv.ofFinrankEq (rank (p := p) (q := q) rfl).symm).toHomeomorph.isOpenEmbedding)

theorem pointChart_zero :
    T.pointChart 0 = T.core ((Singular.SphereCharts.chart (pole p)).symm 0).val := by
  simp only [pointChart,comp_apply,map_zero]
  rfl

variable [T1Space X] [PathConnectedSpace A] (he : range i = (range T.core)ᶜ)
  (hi : IsOpenEmbedding i)
include he hi

/-- Remove every core point except the one already absent in the target. -/
theorem partial_group (c : Sphere p) (hq : 2 ≤ q) (a : A)
    {j : C(A,↥({T.core c}ᶜ : Set X))} (hj : ∀ x, (j x).val = i x) :
    Bijective (FundamentalGroup.map j a) := by
  let U := ({T.core c}ᶜ : Set X)
  let B := ↥({c}ᶜ : Set (Sphere p))
  let v : B × E (q+1) → ↥U := fun z => ⟨T.map (z.1.val,z.2),fun h =>
    z.1.property (congrArg Prod.fst (T.emb.injective (eq_of_mem_singleton h)))⟩
  have ho : IsOpenEmbedding (Subtype.val : ↥U → X) := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hv : IsOpenEmbedding v := IsOpenEmbedding.of_comp v ho
    (T.emb.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))
  have hj' : IsOpenEmbedding j := IsOpenEmbedding.of_comp j ho
    (show IsOpenEmbedding (Subtype.val ∘ j) by rw [show Subtype.val ∘ j = i from funext hj]; exact hi)
  have jr (x : ↥U) : x ∈ range j ↔ x.val ∈ (range T.core)ᶜ := by
    rw [← he]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,(hj z).symm.trans (congrArg Subtype.val hz)⟩,
      fun ⟨z,hz⟩ => ⟨z,Subtype.ext ((hj z).trans hz)⟩⟩
  have hc (x : ↥U) : x ∈ range j ∨ x ∈ range v := by
    rw [jr]
    by_cases h : x.val ∈ range T.core
    · obtain ⟨b,hb⟩ := h
      have hne : b ≠ c := fun e => x.property (hb.symm.trans (congrArg T.core e))
      exact Or.inr ⟨(⟨b,hne⟩,0),Subtype.ext hb⟩
    exact Or.inl h
  let w := Prod.map (id : B → B) (Subtype.val : Deleted q → E (q+1))
  have hw : range j ∩ range v = range (v ∘ w) := by
    ext y
    constructor
    · rintro ⟨h,z,rfl⟩
      have hz : z.2 ≠ 0 := fun e => (jr _).mp h (T.map_core_iff.mpr e)
      exact ⟨(z.1,⟨z.2,hz⟩),rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨(jr _).mpr (fun h => z.2.property (T.map_core_iff.mp h)),w z,rfl⟩
  have : SimplyConnectedSpace B := (sphereChart c).simplyConnectedSpace
  have : SimplyConnectedSpace (B × E (q+1)) := ProductTube.simplyConnected_prod
  apply PathCover.bijective hj' hv.isOpen_range hc _ (simple_range hv.isEmbedding) a
  rw [hw]
  have := deleted_simple hq
  have : SimplyConnectedSpace (B × Deleted q) := ProductTube.simplyConnected_prod
  exact simple_range (hv.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))

theorem codim_group (hp : 1 ≤ p) (hq : 2 ≤ q) (a : A) :
    Bijective (FundamentalGroup.map i a) := by
  let c := ((Singular.SphereCharts.chart (pole p)).symm 0).val
  let U := ({T.core c}ᶜ : Set X)
  let k : C(↥U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hk : IsOpenEmbedding k := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have h (x : A) : i x ∈ U := by
    have hx : i x ∈ range i := mem_range_self x
    rw [he] at hx
    exact fun h => hx ⟨c,(eq_of_mem_singleton h).symm⟩
  let j : C(A,↥U) := ⟨codRestrict i U h,i.continuous.subtype_mk _⟩
  have hj := T.partial_group he hi c hq a (j := j) (fun _ => rfl)
  have hx : range k = {T.pointChart 0}ᶜ := by
    rw [T.pointChart_zero]
    exact Subtype.range_coe
  have := T.fill_connected he hp (by omega)
  have hb := chart_group hk T.pointChart_open hx (by omega) (j a)
  have heq : (FundamentalGroup.map i a : FundamentalGroup A a → _) =
      FundamentalGroup.map k (j a) ∘ FundamentalGroup.map j a := by
    funext g
    rcases g with ⟨⟨p⟩⟩
    rfl
  rw [heq]
  exact hb.comp hj

omit [PathConnectedSpace A] in
theorem codim_simple [SimplyConnectedSpace X] (hp : 1 ≤ p) (hq : 2 ≤ q) :
    SimplyConnectedSpace A := by
  have := T.exterior_connected he hi hp (by omega)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,fun a u => Path.Homotopic.Quotient.eq.mp ?_⟩
  exact congrArg FundamentalGroup.toPath
    ((T.codim_group he hi hp hq a).1
      (a₁ := FundamentalGroup.fromPath ⟦u⟧)
      (a₂ := FundamentalGroup.fromPath ⟦Path.refl a⟧) (Subsingleton.elim _ _))

end Tube

namespace Domain

variable [T2Space X] {B : Type} [TopologicalSpace B] {T : Tube X p q} (D : Domain T A B)
include D

theorem codim_simple [T1Space A] [SimplyConnectedSpace A] (hp : 1 ≤ p) (hq : 2 ≤ q) :
    SimplyConnectedSpace B := by
  have := D.before.codim_simple D.incl_range D.incl_open hp hq
  exact D.after.fill_simple (i := D.other D.incl_open D.incl_range)
    (D.next_range D.incl_range) (D.next_open D.incl_open D.incl_range) hq hp

theorem both_connected [PathConnectedSpace A] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    PathConnectedSpace B := by
  have := D.before.exterior_connected D.incl_range D.incl_open hp hq
  exact D.after.fill_connected (i := D.other D.incl_open D.incl_range)
    (D.next_range D.incl_range) hq hp

end Domain
end TwoLink.External.SurgerySpace
