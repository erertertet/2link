module

public import TwoLink.ParafreeProof.Novikov

/-!
# Localizing a one-sided test

Only the sign of finitely many strict height inequalities matters. A
finite alphabet compactness argument gives the inequalities before the
choice of a primitive character and a new basis.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Gradient

open Filter

variable {W Y X : Type} [Group W] {p : ℕ} {ξ : W →* Multiplicative ℤ}
  {K : Subgroup W} {x : X → W} {y : Y → W}

/-- All K-edges are invisible, and all strictly lower y-edges are
invisible. Does that force the y-edges at the identity to be invisible? -/
def OneSide (p : ℕ) (ξ : W →* Multiplicative ℤ) (K : Subgroup W) (y : Y → W) : Prop :=
  ∀ f : W → ZMod p, K ≤ periods f →
    (∀ w, ht ξ w < 0 → ∀ i, delta f w (y i) = 0) →
    ∀ i, delta f 1 (y i) = 0

variable [Fact p.Prime]

/-- Compactness for finite tests, with an optional global condition on a subgroup. -/
theorem local_tests [Finite Y] (fixed : Subgroup W)
    (P : W → W → Prop)
    (h : ∀ f : W → ZMod p, fixed ≤ periods f →
      (∀ w a, P w a → delta f w a = 0) → ∀ i, delta f 1 (y i) = 0) :
    ∃ S : Finset W, ∀ f : W → ZMod p, fixed ≤ periods f →
      (∀ w ∈ S, ∀ a, P w a → delta f w a = 0) → ∀ i, delta f 1 (y i) = 0 := by
  classical
  by_contra! hn
  choose f hf hp j hj using hn
  obtain ⟨g,hg⟩ := finite_limit f
  have dg := delta_limit _ hg
  have hk : fixed ≤ periods g := by
    intro a ha w
    obtain ⟨s,hs⟩ := (dg w a).exists
    exact delta_eq_zero.mp (hs.symm.trans (delta_eq_zero.mpr (hf s ha w)))
  have he : ∀ w a, P w a → delta g w a = 0 := by
    intro w a ha
    obtain ⟨s,hs,ee⟩ := ((in_test w).and (dg w a)).exists
    exact ee.symm.trans (hp s w hs a ha)
  obtain ⟨i,hi⟩ : ∃ i, ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset W)) : Filter (Finset W)),
      j s = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨s,hs,ee⟩ := (hi.and (dg 1 (y i))).exists
  exact hj s (by rw [hs,ee,h g hk he])

theorem OneSide.local_signs [Finite Y] (h : OneSide p ξ K y) :
    ∃ S : Finset W, ∀ χ : W →* Multiplicative ℤ,
      (∀ w ∈ S, ht ξ w < 0 → ht χ w < 0) → OneSide p χ K y := by
  obtain ⟨S,hs⟩ := local_tests (p := p) (y := y) K
    (fun w a => ht ξ w < 0 ∧ a ∈ Set.range y)
    (fun f hf hh => h f hf (fun w hw i => hh w _ ⟨hw,i,rfl⟩))
  refine ⟨S,fun χ hχ f hf hy => hs f hf ?_⟩
  rintro w hw _ ⟨lt,i,rfl⟩
  exact hy w (hχ _ hw lt) i

omit [Fact p.Prime] in
/-- Multiplication of the y-letters on the right by members of K is invisible. -/
theorem OneSide.change_extra (h : OneSide p ξ K y)
    {y' : Y → W} (he : ∀ i, (y i)⁻¹ * y' i ∈ K) : OneSide p ξ K y' := by
  intro f hf hy i
  have e (w : W) (j : Y) : delta f w (y' j) = delta f w (y j) := by
    have hq := hf (he j) (w * y j)
    rw [mul_assoc,mul_inv_cancel_left] at hq
    rw [delta,delta,hq]
  rw [e]
  exact h f hf (fun w hw j => (e _ _).symm.trans (hy w hw j)) i

theorem OneSide.bounded [Finite Y] (h : OneSide p ξ K y)
    (hg : ∀ H : Subgroup W, (∀ j, x j ∈ H) → K ≤ H) :
    ∃ d, Back p ξ x y d := by
  let P (w a : W) := a ∈ Set.range x ∨ (ht ξ w < 0 ∧ a ∈ Set.range y)
  have all (f : W → ZMod p) (_ : (⊥ : Subgroup W) ≤ periods f)
      (hp : ∀ w a, P w a → delta f w a = 0) : ∀ i, delta f 1 (y i) = 0 := by
    apply h f (hg _ (fun j w => delta_eq_zero.mp (hp w _ (Or.inl ⟨j,rfl⟩))))
    exact fun w hw i => hp _ _ (Or.inr ⟨hw,i,rfl⟩)
  obtain ⟨S,hs⟩ := local_tests ⊥ P all
  obtain ⟨n,_,hn⟩ := finite_height ξ S 0
  obtain ⟨d,hd,hl⟩ := finite_height ξ⁻¹ S n
  refine ⟨d,fun f hx hy => hs f bot_le ?_⟩
  intro w hw a ha
  have h₁ := hn _ hw
  have h₂ := hl _ hw
  rw [ht_flip] at h₂
  rcases ha with ⟨j,rfl⟩|⟨e,j,rfl⟩
  · exact hx w (by omega) (by omega) j
  · exact hy w (by omega) e j

theorem OneSide.both [Finite Y] (h : OneSide p ξ K y) (h' : OneSide p ξ⁻¹ K y)
    (hg : ∀ H : Subgroup W, (∀ j, x j ∈ H) → K ≤ H) :
    ∃ d, Back p ξ x y d ∧ Back p ξ⁻¹ x y d := by
  obtain ⟨d,hd⟩ := h.bounded hg
  obtain ⟨e,he⟩ := h'.bounded hg
  exact ⟨max d e,hd.mono (le_max_left _ _),he.mono (le_max_right _ _)⟩

end TwoLink.Algebra.Gradient
