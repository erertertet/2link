module

public import TwoLink.ParafreeProof.Normalize

/-!
# A primitive perturbation in a prescribed cone

Two integral coordinates on the finite cover restrict to the two
coordinate characters of a pair of elements in the comparison image.
A Bézout identity, with explicit coefficients, supplies a height-one
element in the image. No density assertion about rational characters
is used.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Gradient

variable {W Y F : Type} [Group W] [Group F] {p : ℕ} {K : Subgroup W}
  {ξ : W →* Multiplicative ℤ} {z : Y → W}

lemma ht_pow (ξ : W →* Multiplicative ℤ) (w : W) (l : ℤ) :
    ht ξ (w^l) = l * ht ξ w := by
  simp only [ht,map_zpow,toAdd_zpow,zsmul_eq_mul,Int.cast_id]

lemma ht_scale (ξ ψ : W →* Multiplicative ℤ) (l : ℤ) (w : W) :
    ht (ξ^l * ψ) w = l * ht ξ w + ht ψ w := by
  simp [ht]

theorem sign_bound (ψ : W →* Multiplicative ℤ) (S : Finset W) :
    ∃ n : ℤ, 0 < n ∧ ∀ l : ℤ, n ≤ l →
      ∀ w ∈ S, ht ξ w < 0 → ht (ξ^l * ψ) w < 0 := by
  obtain ⟨n,_,hn⟩ := finite_height ψ S 0
  refine ⟨(n:ℤ)+1,by omega,fun l hl w hw he => ?_⟩
  have h₁ := hn w hw
  have h₂ := Int.mul_le_mul_of_nonneg_left (show ht ξ w ≤ -1 by omega)
    (show 0 ≤ l by omega)
  rw [ht_scale]
  omega

theorem OneSide.cone [Fact p.Prime] [Finite Y]
    (h : OneSide p ξ K z) (h' : OneSide p ξ⁻¹ K z) (ψ : W →* Multiplicative ℤ) :
    ∃ n : ℤ, 0 < n ∧ ∀ l : ℤ, n ≤ l →
      OneSide p (ξ^l * ψ) K z ∧ OneSide p (ξ^l * ψ)⁻¹ K z := by
  obtain ⟨S,hs⟩ := h.local_signs
  obtain ⟨T,ht⟩ := h'.local_signs
  obtain ⟨a,ha,h₁⟩ := sign_bound (ξ := ξ) ψ S
  obtain ⟨b,hb,h₂⟩ := sign_bound (ξ := ξ⁻¹) ψ⁻¹ T
  refine ⟨max a b,by omega,fun l hl => ⟨hs _ (h₁ l (by omega)),ht _ ?_⟩⟩
  rw [mul_inv,← inv_zpow]
  exact h₂ l (by omega)

/-- The two required coordinate directions for an inclusion or comparison
map. The elements a and b belong to the domain. -/
def TwoCoordinates (j : F →* W) : Prop :=
  ∃ (a b : F) (α β : W →* Multiplicative ℤ),
    ht α (j a) = 1 ∧ ht α (j b) = 0 ∧ ht β (j b) = 1

theorem primitive [Fact p.Prime] [Finite Y] {j : F →* W} (coord : TwoCoordinates j)
    (h : OneSide p ξ j.range z) (h' : OneSide p ξ⁻¹ j.range z) :
    ∃ χ : W →* Multiplicative ℤ, (∃ v : F, χ (j v) = .ofAdd 1) ∧
      OneSide p χ j.range z ∧ OneSide p χ⁻¹ j.range z := by
  obtain ⟨a,b,α,β,ha,hb,hc⟩ := coord
  let c := ht ξ (j b)
  by_cases hz : c = 0
  · obtain ⟨n,_,hn⟩ := h.cone h' β
    refine ⟨_,⟨b,?_⟩,hn n le_rfl⟩
    apply Multiplicative.toAdd.injective
    change ht _ _ = 1
    rw [ht_scale,show ht ξ (j b) = 0 from hz,hc,mul_zero,zero_add]
  obtain ⟨n,hp,hn⟩ := h.cone h' α
  let l := n * c * c
  have hl : n ≤ l := by
    have hc : 1 ≤ c*c := by nlinarith [sq_pos_of_ne_zero hz]
    simpa [l,mul_assoc] using Int.mul_le_mul_of_nonneg_left hc hp.le
  let u := ht ξ (j a)
  let v := a^(1-l*u) * b^(n*c*u*u)
  refine ⟨_,⟨v,?_⟩,hn l hl⟩
  apply Multiplicative.toAdd.injective
  change ht _ _ = 1
  rw [show v = a^(1-l*u)*b^(n*c*u*u) from rfl,map_mul,map_zpow,map_zpow,
    ht_mul,ht_pow,ht_pow,ht_scale,ht_scale,ha,hb]
  dsimp only [u,l,c]
  ring

end TwoLink.Algebra.Gradient
