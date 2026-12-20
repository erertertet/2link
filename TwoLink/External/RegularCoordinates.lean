module

public import TwoLink.External.RegularTube

/-!
# Inverse coordinates of a regular tube

The inverse has the original defining function as second coordinate.
The base projection is smooth throughout the open image.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel.Tube

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]
    {P : RegularLevel A B D} {K : Set A} (T : P.Tube K)

abbrev target := T.map '' T.source

lemma mem_target {x : P.Space} (hx : x ∈ T.base) : x.val ∈ T.target :=
  ⟨(x,0),⟨hx,mem_ball_self T.pos⟩,T.center _ hx⟩

lemma target_subset : T.target ⊆ P.U := by
  rintro _ ⟨q,hq,rfl⟩
  exact T.inside _ hq

variable [Nonempty P.Space]

def inv (x : A) : P.Space × B := invFunOn T.map T.source x

lemma inv_mem {x : A} (hx : x ∈ T.target) : T.inv x ∈ T.source := invFunOn_mem hx

lemma inv_right {x : A} (hx : x ∈ T.target) : T.map (T.inv x) = x := invFunOn_eq hx

lemma inv_left {q : P.Space × B} (hq : q ∈ T.source) : T.inv (T.map q) = q :=
  T.inj.leftInvOn_invFunOn hq

lemma inv_zero {x : P.Space} (hx : x ∈ T.base) : T.inv x.val = (x,0) := by
  rw [← T.center x hx]
  exact T.inv_left ⟨hx,mem_ball_self T.pos⟩

lemma inv_snd {x : A} (hx : x ∈ T.target) : (T.inv x).2 = P.g x :=
  (T.proj _ (T.inv_mem hx)).symm.trans (congrArg _ (T.inv_right hx))

lemma inv_smooth {x : A} (hx : x ∈ T.target) :
    ContMDiffAt 𝓘(ℝ,A) (prodModel D B) ∞ T.inv x := by
  obtain ⟨q,hq,rfl⟩ := hx
  have h := T.regular _ hq
  have he : h.localInverse.toPartialEquiv (T.map q) = q :=
    h.localInverse_eventuallyEq_left.self_of_nhds
  have hm := h.continuousAt_localInverse.preimage_mem_nhds
    (T.open_source.mem_nhds (by rw [he]; exact hq))
  apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
  filter_upwards [T.open_image.mem_nhds ⟨q,hq,rfl⟩,h.localInverse_eventuallyEq_right,hm] with y hy hr hs
  exact T.inj (T.inv_mem hy) hs ((T.inv_right hy).trans hr.symm)

def coord : PartialDiffeomorph (prodModel D B) 𝓘(ℝ,A) (P.Space × B) A ∞ :=
  ⟨T.inj.toPartialEquiv T.map T.source,T.open_source,T.open_image,T.smooth,
    fun _ hy => (T.inv_smooth hy).contMDiffWithinAt⟩

end TwoLink.External.RegularLevel.Tube
