module

public import TwoLink.External.SurgeryManifold

/-!
# Recognizing a prescribed smooth surgery

A diffeomorphism of the two core complements which agrees with the
polar transition determines a diffeomorphism from the surgery result
to the second manifold. It has the prescribed formulas on both charts.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.SurgerySpace

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology

variable {n p q : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [ChartedSpace (E n) X] [ChartedSpace (E n) Y]
  {T : Tube X p q} {U : Tube Y q p}

structure Identification (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [ChartedSpace (E n) X] [ChartedSpace (E n) Y]
    (T : Tube X p q) (U : Tube Y q p) where
  common : T.old ≃ₘ⟮𝓡 n,𝓡 n⟯ U.old
  on_tube : ∀ z : Patch p q, ∀ h : T.map z ∈ T.old,
    (common ⟨T.map z,h⟩).val = U.map (flip z)

namespace Identification

variable (D : Identification n T U)

def map : T.Result → Y :=
  OpenJoin.descend T.exchange (fun x => (D.common x).val) U.map

lemma keep (x : T.old) : D.map (T.keep x) = (D.common x).val := rfl

lemma insert (z : Patch q p) : D.map (T.insert z) = U.map z := by
  apply OpenJoin.descend_right T.exchange (f := fun x => (D.common x).val) (g := U.map) _ z
  intro x hx
  obtain ⟨w,hw⟩ := T.source.mp hx
  obtain ⟨x,hx⟩ := x
  change T.map w = x at hw
  subst x
  rw [D.on_tube,T.exchange_map]

lemma mixed {x : T.old} {z : Patch q p} (he : D.map (T.keep x) = D.map (T.insert z)) :
    T.keep x = T.insert z := by
  rw [D.keep,D.insert] at he
  have hn := U.map_mem_old.mp (show U.map z ∈ U.old from he ▸ (D.common x).property)
  have hh := T.map_mem_old.mpr (flip_nonzero hn)
  have he' := D.on_tube (flip z) hh
  rw [flip_flip hn] at he'
  exact T.keep_eq_insert.mpr ⟨hn,congrArg Subtype.val
    (D.common.injective (Subtype.ext (he.trans he'.symm)))⟩

lemma bijective : Bijective D.map := by
  constructor
  · intro x y he
    rcases T.cover x with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases T.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact congrArg T.keep (D.common.injective (Subtype.ext he))
    · exact D.mixed he
    · exact (D.mixed he.symm).symm
    rw [D.insert,D.insert] at he
    exact congrArg T.insert (U.emb.injective he)
  intro y
  by_cases h : y ∈ range U.core
  · obtain ⟨v,rfl⟩ := h
    exact ⟨_,D.insert (v,0)⟩
  exact ⟨T.keep (D.common.symm ⟨y,h⟩),
    congrArg Subtype.val (D.common.apply_symm_apply ⟨y,h⟩)⟩

lemma smooth_from {I J K : Type} [TopologicalSpace I] [TopologicalSpace J] [TopologicalSpace K]
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {D E F : Type} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]
    {i : ModelWithCorners ℝ A D} {j : ModelWithCorners ℝ B E} {k : ModelWithCorners ℝ C F}
    [ChartedSpace D I] [ChartedSpace E J] [ChartedSpace F K]
    {f : I → J} {g : J → K} {x : I} (hl : IsLocalDiffeomorphAt i j ∞ f x)
    (hs : ContMDiffAt i k ∞ (g ∘ f) x) : ContMDiffAt j k ∞ g (f x) := by
  have he : hl.localInverse (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  have hh := he.symm ▸ hs
  apply (hh.comp (f x) hl.contMDiffAt_localInverse).congr_of_eventuallyEq
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  exact congrArg g hy.symm

variable [IsManifold (𝓡 n) ∞ X]

def diffeo (ht : T.Smooth n) (hu : IsLocalDiffeomorph (Model q p) (𝓡 n) ∞ U.map)
    (dim : p + q + 1 = n) :
    letI := T.atlas dim
    T.Result ≃ₘ⟮𝓡 n,𝓡 n⟯ Y := by
  letI := T.atlas dim
  let e := Equiv.ofBijective D.map D.bijective
  refine ⟨e,?_,?_⟩
  · intro x
    rcases T.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · apply smooth_from (T.keep_local ht dim y)
      exact (contMDiff_subtypeVal _).comp y (D.common.contMDiff y)
    apply smooth_from (T.insert_local ht dim z)
    have he : e ∘ T.insert = U.map := funext D.insert
    rw [he]
    exact (hu z).contMDiffAt
  · intro y
    by_cases h : y ∈ range U.core
    · obtain ⟨v,rfl⟩ := h
      apply smooth_from (hu (v,0))
      have he : e.symm ∘ U.map = T.insert := by
        funext z
        exact e.symm_apply_eq.mpr (D.insert z).symm
      rw [he]
      exact (T.insert_local ht dim _).contMDiffAt
    apply (contMDiffAt_subtype_iff (f := e.symm) (x := (⟨y,h⟩ : U.old))).mp
    have he : (fun x : U.old => e.symm x.val) = T.keep ∘ D.common.symm := by
      funext x
      apply e.symm_apply_eq.mpr
      exact congrArg Subtype.val (D.common.apply_symm_apply x).symm
    change ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x : U.old => e.symm x.val) ⟨y,h⟩
    rw [he]
    exact (T.keep_local ht dim _).contMDiffAt.comp _ (D.common.symm.contMDiff _)

lemma diffeo_keep (ht : T.Smooth n) (hu : IsLocalDiffeomorph (Model q p) (𝓡 n) ∞ U.map)
    (dim : p + q + 1 = n) (x : T.old) :
    D.diffeo ht hu dim (T.keep x) = (D.common x).val := rfl

lemma diffeo_insert (ht : T.Smooth n) (hu : IsLocalDiffeomorph (Model q p) (𝓡 n) ∞ U.map)
    (dim : p + q + 1 = n) (z : Patch q p) :
    D.diffeo ht hu dim (T.insert z) = U.map z := D.insert z

end Identification

end TwoLink.External.SurgerySpace
