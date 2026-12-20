module

public import TwoLink.External.SingularLocalExcision
public import TwoLink.External.DiagPair

/-!
# Local integral generators and boundary classes

The relative boundary map takes a chain representing a class supported on K
to its boundary in the complement. For a contractible ambient space it
identifies positive-dimensional complement homology with relative homology
one degree higher. We keep generators as actual chains.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Local

open Set Topology Function External.Diag
open Ambient (H)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {K L : Set X} {a b : Chain n X}

def wholeCycle (n : ℕ) (K : Set X) : Cyc n K →+ cycles n Kᶜ univ where
  toFun z := ⟨z.val,whole _,z.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def δ (n : ℕ) (K : Set X) : Cyc (n+1) K →+ H n ↥Kᶜ :=
  let e := (Homeomorph.setCongr (univ_inter Kᶜ)).toHomotopyEquiv
  (induced n e).toAddMonoidHom.comp
    ((boundaryClass n Kᶜ univ).comp (wholeCycle (n+1) K))

lemma δ_spec (z : Cyc (n+1) K) :
    ∃ a : Chain n ↥Kᶜ, push n (.subtypeVal _) a = d n z.val ∧ Represents a (δ n K z) := by
  obtain ⟨a,ha,hx⟩ := boundaryClass_spec (wholeCycle (n+1) K z)
  let e := (Homeomorph.setCongr (univ_inter Kᶜ)).toContinuousMap
  exact ⟨push n e a,by rw [← push_comp]; exact ha,hx.push e⟩

theorem δ_eq (z : Cyc (n+1) K) {x : H n ↥Kᶜ} (a : Chain n ↥Kᶜ)
    (ha : push n (.subtypeVal _) a = d n z.val) (hx : Represents a x) : δ n K z = x := by
  obtain ⟨b,hb,hy⟩ := δ_spec z
  have h : b = a := push_injective n (f := .subtypeVal _) Subtype.val_injective
    (hb.trans ha.symm)
  exact hy.unique (h.symm ▸ hx)

theorem δ_mono (h : L ⊆ K) (z : Cyc (n+1) K) :
    δ n L ⟨z.val,cyc_mono h z.property⟩ =
      Ambient.push n (.inclusion (compl_subset_compl.mpr h)) (δ n K z) := by
  obtain ⟨a,ha,hx⟩ := δ_spec z
  refine δ_eq _ _ ?_ (hx.push _)
  rw [← push_comp]
  exact ha

theorem δ_zero_iff (z : Cyc (n+1) K) :
    δ n K z = 0 ↔ ∃ a, Inside Kᶜ a ∧ d n a = d n z.val := by
  let e := (Homeomorph.setCongr (univ_inter Kᶜ)).toHomotopyEquiv
  change induced n e (boundaryClass n Kᶜ univ (wholeCycle _ K z)) = 0 ↔ _
  rw [map_eq_zero_iff _ (induced n e).injective,boundaryClass_zero_iff,univ_inter]
  rfl

theorem δ_bdy (z : Cyc (n+1) K) (h : z.val ∈ Bdy (n+1) K) : δ n K z = 0 := by
  obtain ⟨w,hw⟩ := bdy_iff.mp h
  exact (δ_zero_iff z).mpr ⟨_,hw,by rw [map_sub,d_d,sub_zero]⟩

theorem δ_bounds [ContractibleSpace X] (z : Cyc (n+1) K) :
    δ n K z = 0 ↔ z.val ∈ Bdy (n+1) K := by
  let := (Homeomorph.Set.univ X).contractibleSpace
  let e := (Homeomorph.setCongr (univ_inter Kᶜ)).toHomotopyEquiv
  change induced n e (boundaryClass n Kᶜ univ (wholeCycle _ K z)) = 0 ↔ _
  rw [map_eq_zero_iff _ (induced n e).injective,boundaryClass_bounds]
  rfl

theorem δ_surjective [ContractibleSpace X] : Surjective (δ (n+1) K) := by
  let := (Homeomorph.Set.univ X).contractibleSpace
  let e := (Homeomorph.setCongr (univ_inter Kᶜ)).toHomotopyEquiv
  intro y
  obtain ⟨x,rfl⟩ := (induced (n+1) e).surjective y
  obtain ⟨z,rfl⟩ := boundaryClass_surjective (U:=univ) (O:=Kᶜ) x
  exact ⟨⟨z.val,z.property.2⟩,rfl⟩

/-- The chain a represents an infinite cyclic generator of Hₙ(X,X ∖ K). -/
structure Generator (K : Set X) (a : Chain n X) : Prop where
  cyc : a ∈ Cyc n K
  spans : ∀ b ∈ Cyc n K, ∃ k : ℤ, b - k • a ∈ Bdy n K
  free : ∀ k : ℤ, k • a ∈ Bdy n K → k = 0

namespace Generator

theorem unique (ha : Generator K a) {r s : ℤ}
    (hr : b - r • a ∈ Bdy n K) (hs : b - s • a ∈ Bdy n K) : r = s := by
  apply sub_eq_zero.mp
  apply ha.free
  rw [sub_zsmul,← sub_eq_add_neg,show r • a - s • a = (b - s • a) - (b - r • a) by abel]
  exact (Bdy n K).sub_mem hs hr

theorem of_openEmbedding {f : C(X,Y)} {S : Set Y} (hf : IsOpenEmbedding f)
    (hs : IsClosed S) (hr : S ⊆ range f) (ha : Generator (f ⁻¹' S) a) :
    Generator S (push n f a) := by
  refine ⟨cyc_push f ha.cyc,?_,?_⟩
  · intro c hc
    obtain ⟨b,hb,he⟩ := excision_surj hf hs hr hc
    obtain ⟨k,hk⟩ := ha.spans b hb
    have h := (Bdy n S).add_mem he (bdy_push f hk)
    rw [map_sub,map_zsmul,sub_add_sub_cancel] at h
    exact ⟨k,h⟩
  intro k hk
  rw [← map_zsmul] at hk
  exact ha.free k (excision_inj hf hs hr hk)

theorem of_boundary [ContractibleSpace X] (z : Cyc (n+2) K) (e : H (n+1) ↥Kᶜ ≃+ ℤ)
    (he : e (δ (n+1) K z) = 1) : Generator K z.val := by
  refine ⟨z.property,?_,?_⟩
  · intro b hb
    let v : Cyc (n+2) K := ⟨b,hb⟩
    let k := e (δ (n+1) K v)
    refine ⟨k,(δ_bounds (v - k • z)).mp ?_⟩
    apply e.injective
    rw [map_sub,map_zsmul,map_sub,map_zsmul,he,zsmul_eq_mul,mul_one,map_zero]
    exact sub_self k
  intro k hk
  have h := congrArg e (δ_bdy (k • z) hk)
  rwa [map_zsmul,map_zsmul,he,zsmul_eq_mul,mul_one,map_zero] at h

end Generator
end TwoLink.Singular.Local
