module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.PGroup

/-!
# Lifting subgroup maps using the regular wreath product

Let q : G → Q be onto with kernel W. Every map f : W → K can be read
at the identity coordinate of a map G → K ≀ᵣ Q lying over q. If Q and K
are finite p-groups, the target remains a finite p-group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

variable {G Q K : Type} [Group G] [Group Q] [Group K] {p : ℕ}

lemma section_one (q : G →* Q) (hq : Function.Surjective q) :
    ∃ s : Q → G, (∀ x, q (s x) = x) ∧ s 1 = 1 := by
  choose t ht using hq
  exact ⟨fun x => t x * (t 1)⁻¹, fun x => by rw [map_mul, map_inv, ht, ht, inv_one, mul_one],
    mul_inv_cancel _⟩

theorem wreath_lift (q : G →* Q) (hq : Function.Surjective q)
    {W : Subgroup G} (hw : ∀ g, q g = 1 ↔ g ∈ W) (f : W →* K) :
    ∃ F : G →* K ≀ᵣ Q, (∀ g, (F g).right = q g) ∧ (∀ w : W, (F w).left 1 = f w) := by
  obtain ⟨s,hs,h1⟩ := section_one q hq
  let a (g : G) (x : Q) : W :=
    ⟨(s x)⁻¹ * g * s ((q g)⁻¹ * x), (hw _).mp (by
      rw [map_mul, map_mul, map_inv, hs, hs]
      group)⟩
  have ha (g h : G) (x : Q) : a (g*h) x = a g x * a h ((q g)⁻¹ * x) := by
    apply Subtype.ext
    change (s x)⁻¹ * (g*h) * s ((q (g*h))⁻¹ * x) =
      (s x)⁻¹ * g * s ((q g)⁻¹ * x) *
        ((s ((q g)⁻¹ * x))⁻¹ * h * s ((q h)⁻¹ * ((q g)⁻¹ * x)))
    rw [map_mul, mul_inv_rev, mul_assoc (q h)⁻¹]
    group
  let F (g : G) : K ≀ᵣ Q := ⟨fun x => f (a g x), q g⟩
  have hm (g h : G) : F (g*h) = F g * F h := by
    ext x
    · change f (a (g*h) x) = f (a g x) * f (a h ((q g)⁻¹ * x))
      rw [ha, map_mul]
    · exact map_mul q g h
  refine ⟨MonoidHom.mk' F hm, fun _ => rfl, fun w => congrArg f ?_⟩

  apply Subtype.ext
  change (s 1)⁻¹ * (w : G) * s ((q w)⁻¹ * 1) = _
  rw [(hw w).mpr w.property, inv_one, one_mul, h1, inv_one, one_mul, mul_one]

/-- Restrict a map over q to its identity coordinate on the kernel. -/
def wreath_restrict (q : G →* Q) (W : Subgroup G) (hw : ∀ g, q g = 1 ↔ g ∈ W)
    (F : G →* K ≀ᵣ Q) (h : ∀ g, (F g).right = q g) : W →* K :=
  MonoidHom.mk' (fun w => (F w).left 1) (by
    intro w v
    rw [Subgroup.coe_mul, map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, h,
      (hw w).mpr w.property, inv_one, one_mul])

variable [Finite Q] [Finite K] [Fact p.Prime]

theorem pgroup_prod (hK : IsPGroup p K) (hQ : IsPGroup p Q) : IsPGroup p (K × Q) := by
  obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hK
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp hQ
  exact IsPGroup.of_card (n := i+j) (by rw [Nat.card_prod, hi, hj, pow_add])

theorem pgroup_wreath (hK : IsPGroup p K) (hQ : IsPGroup p Q) : IsPGroup p (K ≀ᵣ Q) := by
  obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hK
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp hQ
  exact IsPGroup.of_card (n := i * Nat.card Q + j)
    (by rw [RegularWreathProduct.card, hi, hj, pow_add, pow_mul])

end TwoLink.Algebra
