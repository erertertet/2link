module

public import TwoLink.External.MorseFlowLocal
public import TwoLink.External.MorseFlowIterate

/-!
# The regular band theorem of Morse theory

If a smooth height function has no critical points on a compact band,
the whole band is a product. The two coordinate changes are smooth on
ambient neighborhoods, so the formulas also apply to smooth maps whose
images are on an extreme level.

This construction uses finitely many local corrections and one fixed
time subdivision. It does not require existence of a global flow.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

structure Trivialization (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (a b : ℝ) where
  go : X × ℝ → X
  back : X × ℝ → X
  center : ∀ x, f x ∈ Icc a b → go (x,0) = x
  forward : ∀ x, f x ∈ Icc a b → ∀ t, f x + t ∈ Icc a b → Valid n f 1 go back (x,t)
  reverse : ∀ x, f x ∈ Icc a b → ∀ t, f x - t ∈ Icc a b → Valid n f (-1) back go (x,t)

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {a b : ℝ}

namespace Step

theorem subdivide (T : Step n f (f ⁻¹' Icc a b)) :
    ∃ N : ℕ, 0 < (N:ℝ) ∧ ∀ t : ℝ, |t| ≤ |b-a| → |(N:ℝ)⁻¹ * t| < T.radius := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|b-a| / T.radius)
  have h₁ := lt_of_le_of_lt (div_nonneg (abs_nonneg _) T.pos.le) hN
  refine ⟨N,h₁,?_⟩
  intro t ht
  rw [mul_comm,← div_eq_mul_inv,abs_div,abs_of_pos h₁,div_lt_iff₀ h₁,mul_comm]
  exact ht.trans_lt ((div_lt_iff₀ T.pos).mp hN)

theorem product (T : Step n f (f ⁻¹' Icc a b)) :
    ∃ (L : Trivialization n f a b) (N : ℕ), 0 < N ∧
      L.go = journey T.go N ∧ L.back = journey T.back N := by
  obtain ⟨N,hN,hn⟩ := T.subdivide
  refine ⟨⟨journey T.go N,journey T.back N,
    fun x hx => journey_zero N (T.center x hx),?_,?_⟩,N,by exact_mod_cast hN,rfl,rfl⟩
  · intro x hx t ht
    have hs : |(N:ℝ)⁻¹ * t| < T.radius := by
      apply hn t
      apply le_trans _ (le_abs_self _)
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    exact valid_journey N hN (fun y hy => T.forward y hy _ hs) hx (by simpa using ht)
  intro x hx t ht
  have hs : |(N:ℝ)⁻¹ * t| < T.radius := by
    apply hn t
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
  exact valid_journey N hN (fun y hy => T.reverse y hy _ hs) hx (by simpa [sub_eq_add_neg] using ht)

end Step

namespace Trivialization

variable (L : Trivialization n f a b) {x : X} {t : ℝ}

lemma go_smooth (hx : f x ∈ Icc a b) (ht : f x + t ∈ Icc a b) :
    ContMDiffAt (timeModel n) (𝓡 n) ∞ L.go (x,t) := (L.forward x hx t ht).smooth

lemma back_smooth (hx : f x ∈ Icc a b) (ht : f x - t ∈ Icc a b) :
    ContMDiffAt (timeModel n) (𝓡 n) ∞ L.back (x,t) := (L.reverse x hx t ht).smooth

lemma go_height (hx : f x ∈ Icc a b) (ht : f x + t ∈ Icc a b) :
    f (L.go (x,t)) = f x + t := by simpa using (L.forward x hx t ht).height

lemma back_height (hx : f x ∈ Icc a b) (ht : f x - t ∈ Icc a b) :
    f (L.back (x,t)) = f x - t := by simpa [sub_eq_add_neg] using (L.reverse x hx t ht).height

lemma back_go (hx : f x ∈ Icc a b) (ht : f x + t ∈ Icc a b) :
    L.back (L.go (x,t),t) = x := (L.forward x hx t ht).cancel

lemma go_back (hx : f x ∈ Icc a b) (ht : f x - t ∈ Icc a b) :
    L.go (L.back (x,t),t) = x := (L.reverse x hx t ht).cancel

lemma back_center (hx : f x ∈ Icc a b) : L.back (x,0) = x := by
  have he := L.back_go (t := 0) hx (by simpa)
  rwa [L.center x hx] at he

lemma slice_inj (t : ℝ) :
    InjOn (fun x => L.go (x,t)) {x | f x ∈ Icc a b ∧ f x + t ∈ Icc a b} :=
  fun _ hx _ hy h => (L.back_go hx.1 hx.2).symm.trans
    ((congrArg (fun y => L.back (y,t)) h).trans (L.back_go hy.1 hy.2))

end Trivialization

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem regular_band (hf : Smooth n f) (hk : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ x, f x ∈ Icc a b → ¬ Critical n f x) :
    Nonempty (Trivialization n f a b) := by
  obtain ⟨G,hG,_⟩ := (Shift.still n X).complete hf hk hr
  obtain ⟨T,_⟩ := G.step hk hG
  exact ⟨T.product.choose⟩

end TwoLink.External.Morse
