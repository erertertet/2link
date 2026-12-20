module

public import TwoLink.Reduction

/-!
# Gluing two punctured fillings along a parametrized product collar

Each half comes from just one filling. Its map is defined on the cylinder
for convenience, with no conditions on the unused side away from the seam.
The two heights need not be monotone. We check the local immersion condition
across the seam, identify the local complements in finite dimensions and
prove global embeddedness and disjointness.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Manifold
open scoped Manifold ContDiff unitInterval Topology

variable {m : ℕ} {L₀ L₁ U : TwoLink m}

def midpoint : I := ⟨1/2, by constructor <;> norm_num⟩

theorem midpoint_pos : 0 < midpoint := by
  change (0:ℝ) < 1/2
  norm_num

theorem midpoint_lt_one : midpoint < 1 := by
  change (1:ℝ)/2 < 1
  norm_num

/-- A punctured disk family on one side of the seam. The relation `r`
orders height from the prescribed boundary `a` toward the seam. The
injectivity field includes disjointness across distinct labels. -/
structure Half (L U : TwoLink m) (a : I) (r : I → I → Prop) where
  map : Fin m → Sphere 2 × I → Sphere 4 × I
  immersion : ∀ i p, r p.2 midpoint → IsImmersionAt
    ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ (map i) p
  inj : ∀ i j p q, r p.2 midpoint → r q.2 midpoint → map i p = map j q → i = j ∧ p = q
  boundary : ∀ i x, map i (x, a) = (L.component i x, a)
  interior : ∀ i x t, r a t → r t midpoint →
    r a (map i (x,t)).2 ∧ r (map i (x,t)).2 midpoint
  collar : ∀ i (x : Sphere 2), map i =ᶠ[𝓝 (x,midpoint)] Prod.map (U.component i) id

abbrev LowerHalf (L U : TwoLink m) := Half L U 0 (· < ·)
abbrev UpperHalf (L U : TwoLink m) := Half L U 1 (· > ·)

/-- The remaining single-filling construction. The seam link is fixed for
each component count before the input link or its disks are chosen. -/
def Puncture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ U : TwoLink n, ∀ L : TwoLink n, SliceDisks L →
    Nonempty (LowerHalf L U) ∧ Nonempty (UpperHalf L U)

/-- In a finite-dimensional target, all the complements have the same
dimension, so pointwise immersions suffice for a global immersion. -/
theorem immersion_of_pointwise {A B H K M N : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace H] [TopologicalSpace K]
    {I₁ : ModelWithCorners ℝ A H} {I₂ : ModelWithCorners ℝ B K}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
    {n : ℕ∞ω} {f : M → N} (hf : ∀ p, IsImmersionAt I₁ I₂ n f p) :
    IsImmersion I₁ I₂ n f := by
  apply IsImmersionOfComplement.isImmersion (F := E (Module.finrank ℝ B - Module.finrank ℝ A))
  intro p
  let h := hf p
  have : FiniteDimensional ℝ h.complement := FiniteDimensional.of_injective
    (h.equiv.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ A h.complement))
    (h.equiv.injective.comp LinearMap.inr_injective)
  have he := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at he
  have hd : Module.finrank ℝ h.complement =
      Module.finrank ℝ (E (Module.finrank ℝ B - Module.finrank ℝ A)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, ← he, Nat.add_sub_cancel_left]
  exact (IsImmersionAtOfComplement.congr_F (ContinuousLinearEquiv.ofFinrankEq hd)).mp
    h.isImmersionAtOfComplement_complement

namespace Glue

variable (A : LowerHalf L₀ U) (B : UpperHalf L₁ U)

/-- We use the lower map at the seam, where its value agrees with the
upper map. -/
def cylinder (i : Fin m) (p : Sphere 2 × I) : Sphere 4 × I :=
  if p.2 ≤ midpoint then A.map i p else B.map i p

theorem seam (i : Fin m) (x : Sphere 2) :
    cylinder A B i =ᶠ[𝓝 (x,midpoint)] Prod.map (U.component i) id := by
  filter_upwards [A.collar i x, B.collar i x] with p ha hb
  simp only [cylinder, ha, hb, ite_self]

theorem immersion (i : Fin m) :
    IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ (cylinder A B i) := by
  apply immersion_of_pointwise
  rintro ⟨x,t⟩
  rcases lt_trichotomy t midpoint with ht | rfl | ht
  · refine (A.immersion i (x,t) ht).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds ht)] with p hp
    exact (ite_eq_left (le_of_lt hp)).symm
  · have h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞
        (Prod.map (U.component i) (id : I → I)) :=
      (U.smoothEmbedding i).prodMap IsSmoothEmbedding.id
    exact (h.isImmersion.isImmersionAt _).congr_of_eventuallyEq (seam A B i x).symm
  · refine (B.immersion i (x,t) ht).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds ht)] with p hp
    exact (ite_eq_right (not_le.mpr hp)).symm

theorem below (i : Fin m) (p : Sphere 2 × I) (h : p.2 < midpoint) :
    (cylinder A B i p).2 < midpoint := by
  rw [cylinder, ite_eq_left h.le]
  rcases eq_or_lt_of_le (show (0 : I) ≤ p.2 from p.2.property.1) with he | he
  · obtain ⟨x,t⟩ := p
    change 0 = t at he
    subst t
    rw [A.boundary]
    exact midpoint_pos
  exact (A.interior i p.1 p.2 he h).2

theorem above (i : Fin m) (p : Sphere 2 × I) (h : midpoint < p.2) :
    midpoint < (cylinder A B i p).2 := by
  rw [cylinder, ite_eq_right h.not_ge]
  rcases eq_or_lt_of_le (show p.2 ≤ (1 : I) from p.2.property.2) with he | he
  · obtain ⟨x,t⟩ := p
    change t = 1 at he
    subst t
    rw [B.boundary]
    exact midpoint_lt_one
  exact (B.interior i p.1 p.2 he h).2

/-- A common image point specifies both its component and its parameters.
The strict inequalities separate the two open sides from the seam. -/
theorem inj (i j : Fin m) (p q : Sphere 2 × I)
    (h : cylinder A B i p = cylinder A B j q) : i = j ∧ p = q := by
  obtain ⟨x,s⟩ := p
  obtain ⟨y,t⟩ := q
  rcases lt_trichotomy s midpoint with hs | rfl | hs
  · have hl := below A B i (x,s) hs
    rw [h] at hl
    rcases lt_trichotomy t midpoint with ht | rfl | ht
    · exact A.inj i j (x,s) (y,t) hs ht (by
        simpa only [cylinder, ite_eq_left hs.le, ite_eq_left ht.le] using h)
    · rw [(seam A B j y).eq_of_nhds] at hl
      exact (lt_irrefl midpoint hl).elim
    · exact (lt_asymm hl (above A B j (y,t) ht)).elim
  · rw [(seam A B i x).eq_of_nhds] at h
    rcases lt_trichotomy t midpoint with ht | rfl | ht
    · have hl := below A B j (y,t) ht
      rw [← h] at hl
      exact (lt_irrefl midpoint hl).elim
    · rw [(seam A B j y).eq_of_nhds] at h
      have he : U.component i x = U.component j y := congrArg Prod.fst h
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (U.disjoint hne) ⟨x,he⟩ ⟨y,rfl⟩
      subst j
      exact ⟨rfl, Prod.ext ((U.smoothEmbedding i).isEmbedding.injective he) rfl⟩
    · have hu := above A B j (y,t) ht
      rw [← h] at hu
      exact (lt_irrefl midpoint hu).elim
  · have hu := above A B i (x,s) hs
    rw [h] at hu
    rcases lt_trichotomy t midpoint with ht | rfl | ht
    · exact (lt_asymm hu (below A B j (y,t) ht)).elim
    · rw [(seam A B j y).eq_of_nhds] at hu
      exact (lt_irrefl midpoint hu).elim
    · exact B.inj i j (x,s) (y,t) hs ht (by
        simpa only [cylinder, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge] using h)

def concordance : Concordance L₀ L₁ where
  cylinder := cylinder A B
  smoothEmbedding i := by
    have hi := immersion A B i
    exact ⟨hi, (hi.contMDiff.continuous.isClosedEmbedding
      fun p q h => (inj A B i i p q h).2).isEmbedding⟩
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    exact hij (inj A B i j p q hq.symm).1
  bottom i x := by
    rw [cylinder, ite_eq_left midpoint_pos.le, A.boundary]
  top i x := by
    rw [cylinder, ite_eq_right midpoint_lt_one.not_ge, B.boundary]
  interior i x t ht := by
    rcases lt_trichotomy t midpoint with hs | rfl | hs
    · rw [cylinder, ite_eq_left hs.le]
      have h := A.interior i x t ht.1 hs
      exact ⟨h.1, lt_trans h.2 midpoint_lt_one⟩
    · rw [(seam A B i x).eq_of_nhds]
      exact ht
    · rw [cylinder, ite_eq_right hs.not_ge]
      have h := B.interior i x t ht.2 hs
      exact ⟨lt_trans midpoint_pos h.2, h.1⟩

end Glue

theorem punctureAndGlue_of_puncture (hp : Puncture) : PunctureAndGlue := by
  rintro n hn L₀ L₁ ⟨D₀⟩ ⟨D₁⟩
  obtain ⟨U, h⟩ := hp n hn
  obtain ⟨A⟩ := (h L₀ D₀).1
  obtain ⟨B⟩ := (h L₁ D₁).2
  exact ⟨Glue.concordance A B⟩

end TwoLink.External
