module

public import TwoLink.External.MorseBand

/-!
# Building an identification from a height-preserving local diffeomorphism
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Band

open Set Filter Function Manifold NormalForm Topology
open scoped Topology ContDiff Manifold

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    [TopologicalSpace Y] [ChartedSpace (E (n+1)) Y]
    {f : X → ℝ} {g : Y → ℝ} {U : Set ℝ} {p : X → Y}

def of_map [Nonempty X] (hf : Continuous f) (hg : Continuous g) (ho : IsOpen U)
    (hp : ∀ x, f x ∈ U → IsLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ p x)
    (hv : ∀ x, f x ∈ U → g (p x) = f x)
    (hi : InjOn p (f ⁻¹' U)) (hs : ∀ y, g y ∈ U → ∃ x, f x ∈ U ∧ p x = y) :
    Band n f g U where
  e := {
    toFun := p
    invFun := invFunOn p (f ⁻¹' U)
    source := f ⁻¹' U
    target := g ⁻¹' U
    map_source' x hx := by rw [mem_preimage,hv _ hx];exact hx
    map_target' y hy := invFunOn_mem (s := f ⁻¹' U) (hs y hy)
    left_inv' _ hx := hi.leftInvOn_invFunOn hx
    right_inv' y hy := invFunOn_eq (hs y hy)
    open_source := ho.preimage hf
    open_target := ho.preimage hg
    contMDiffOn_toFun := fun _ h => (hp _ h).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hs y hy
      have h := hp x hx
      have ht := (Change.of_local h).symm.tends
      apply ContMDiffAt.contMDiffWithinAt
      apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
      filter_upwards [ht ((ho.preimage hf).mem_nhds hx),
        h.localInverse_eventuallyEq_right] with w hw he
      have hw' : ∃ z ∈ f ⁻¹' U, p z = w := ⟨_,hw,he⟩
      exact hi (invFunOn_mem hw') hw ((invFunOn_eq hw').trans he.symm)
  }
  source _ hx := hx
  target _ hy := hy
  value := hv

lemma identity {g' : X → ℝ} (hf : Continuous f) (ho : IsOpen U)
    (he : ∀ x : X, f x ∈ U → g' x = f x)
    (hb : ∀ x : X, g' x ∈ U → f x ∈ U) : ∃ D : Band n f g' U, ∀ x, D.e x = x := by
  let e : PartialDiffeomorph (𝓡 (n+1)) (𝓡 (n+1)) X X ∞ :=
    { toFun := id
      invFun := id
      source := f ⁻¹' U
      target := f ⁻¹' U
      map_source' _ h := h
      map_target' _ h := h
      left_inv' _ _ := rfl
      right_inv' _ _ := rfl
      open_source := ho.preimage hf
      open_target := ho.preimage hf
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  exact ⟨⟨e,fun _ hx => hx,hb,he⟩,fun _ => rfl⟩

end TwoLink.External.Morse.Band
