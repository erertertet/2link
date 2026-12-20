module

public import TwoLink.External.ConnectComponents

/-!
# Counting components after a local replacement

Outside the interior of a closed block the old and new levels
correspond by the given homeomorphism. If the new part in the
block is path connected, map the old part to its single component.
Pasting along the frontier gives a surjection on path components.
Two old components meeting the block force a strict drop.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology unitInterval
open Set Function Filter Metric

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma strict_card {U V : Type} [Finite U] (f : U → V) (hs : Surjective f) (hn : ¬Injective f) :
    Nat.card V < Nat.card U := by
  classical
  have : Finite V := Finite.of_surjective f hs
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hs) fun he => hn ?_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq he.symm)).mpr hs

lemma card_le_of_map [Finite (ZerothHomotopy X)] {f : X → Y}
    (hc : Continuous f) (hs : Surjective f) :
    Nat.card (ZerothHomotopy Y) ≤ Nat.card (ZerothHomotopy X) := by
  let p := ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun _ _ h => ZerothHomotopy.sound (h.map hc))
  refine Nat.card_le_card_of_surjective p ?_
  intro y
  obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨ZerothHomotopy.mk x,rfl⟩

lemma discrete_lift [DiscreteTopology Y] (p : X → Y) (hp : Continuous p) :
    ∃ f : ZerothHomotopy X → Y, ∀ x, f (ZerothHomotopy.mk x) = p x := by
  have he : ∀ ⦃x y : X⦄ (_ : Path x y), p x = p y := by
    intro x y γ
    have h : p (γ 0) = p (γ 1) :=
      isPreconnected_univ.constant (hp.comp γ.continuous).continuousOn (mem_univ _) (mem_univ _)
    simpa using h
  exact ⟨ZerothHomotopy.lift p he,fun _ => rfl⟩

variable {S K : Set X} {U : Set Y}

theorem drop (e : X ≃ₜ Y) [Finite (ZerothHomotopy S)] [LocallyPathConnectedSpace U]
    (hk : IsClosed K) (he : ∀ x ∉ interior K, e x ∈ U ↔ x ∈ S)
    (hb : IsPathConnected (K ∩ e ⁻¹' U))
    (a b : S) (ha : a.val ∈ K) (hb' : b.val ∈ K) (hn : ¬Joined a b) :
    Nat.card (ZerothHomotopy U) < Nat.card (ZerothHomotopy S) := by
  classical
  obtain ⟨z,hz⟩ := hb.nonempty
  let c := ZerothHomotopy.mk (⟨e z,hz.2⟩ : U)
  have hK (x : X) (hx : x ∈ K) (hu : e x ∈ U) :
      ZerothHomotopy.mk (⟨e x,hu⟩ : U) = c := by
    have h := (hb.joinedIn x ⟨hx,hu⟩ z hz).map e.continuous.continuousOn
    have h' := h.mono (show e '' (K ∩ e ⁻¹' U) ⊆ U from by rintro _ ⟨_,h,rfl⟩;exact h.2)
    exact ZerothHomotopy.sound ((joinedIn_iff_joined hu hz.2).mp h').somePath
  let p (x : S) := if h : e x.val ∈ U then ZerothHomotopy.mk (⟨e x.val,h⟩ : U) else c
  have h₁ (x : S) (hx : x.val ∈ K) : p x = c := by
    unfold p
    split
    · exact hK _ hx _
    rfl
  have h₂ (x : S) (hx : e x.val ∈ U) : p x = ZerothHomotopy.mk (⟨e x.val,hx⟩ : U) :=
    dite_eq_left hx
  have hp : Continuous p := by
    let V : Set S := Subtype.val ⁻¹' K
    let W : Set S := Subtype.val ⁻¹' (interior K)ᶜ
    have hV : IsClosed V := hk.preimage continuous_subtypeVal
    have hW : IsClosed W := isOpen_interior.isClosed_compl.preimage continuous_subtypeVal
    have hcov : V ∪ W = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x.val ∈ interior K
      · exact Or.inl (show x.val ∈ K from interior_subset hx)
      exact Or.inr hx
    have hv : ContinuousOn p V := continuousOn_const.congr h₁
    have hu (x : W) : e x.val.val ∈ U := (he _ x.property).mpr x.val.property
    have hw : ContinuousOn p W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun x : W => (⟨_,hu x⟩ : U)) :=
        (e.continuous.comp continuous_subtypeVal.subtypeVal).subtype_mk _
      exact (ZerothHomotopy.isQuotientMap_mk.continuous.comp hc).congr fun x => (h₂ _ (hu x)).symm
    exact continuousOn_univ.mp (hcov ▸ hv.union_of_isClosed hw hV hW)
  obtain ⟨f,hf⟩ := discrete_lift p hp
  apply strict_card f
  · intro v
    obtain ⟨⟨y,hy⟩,rfl⟩ := ZerothHomotopy.mk_surjective v
    obtain ⟨x,rfl⟩ := e.surjective y
    by_cases hx : x ∈ K
    · exact ⟨ZerothHomotopy.mk a,(hf a).trans ((h₁ a ha).trans (hK _ hx hy).symm)⟩
    let w : S := ⟨x,(he _ (fun hu => hx (interior_subset hu))).mp hy⟩
    exact ⟨ZerothHomotopy.mk w,(hf w).trans (h₂ w hy)⟩
  intro hi
  apply hn
  have he' : f (ZerothHomotopy.mk a) = f (ZerothHomotopy.mk b) := by
    rw [hf,hf,h₁ a ha,h₁ b hb']
  exact Quotient.exact (hi he')

end TwoLink.External.Meridian.Connect
