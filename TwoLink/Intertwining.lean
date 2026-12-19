module

public import TwoLink.HeightAction

/-!
# An integral lift detecting each finite p-group image

The pairs (matrix, group element) compatible with evaluation form a
subgroup of a product of nilpotent groups. Lift the marked generators
into this subgroup using the free-source Stallings argument. Faithfulness
of the regular action then proves containment of kernels.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Triangular.Regular

open Matrix

variable {Q K : Type} [Group Q] [CommGroup K]
  [Group.IsNilpotent (K ≀ᵣ Q)] [DecidableEq (Q → K)] [Fintype (Q → K)]

abbrev Mat (K Q : Type) [CommGroup K] [Group Q] [Group.IsNilpotent (K ≀ᵣ Q)]
    [DecidableEq (Q → K)] [Fintype (Q → K)] := UT (degree (K := K) (Q := Q)) ℤ

def compatible (K Q : Type) [CommGroup K] [Group Q] [Group.IsNilpotent (K ≀ᵣ Q)]
    [DecidableEq (Q → K)] [Fintype (Q → K)] : Subgroup (Mat K Q × Q) where
  carrier := {g | ∀ z, eval (value g.1 *ᵥ z) = shift g.2 (eval z)}
  one_mem' := by
    intro z
    change eval (value (1 : Mat K Q) *ᵥ z) = shift (1 : Q) (eval z)
    funext y
    simp [shift]
  mul_mem' := by
    rintro ⟨A,a⟩ ⟨B,b⟩ h k z
    change ∀ z, eval (value A *ᵥ z) = shift a (eval z) at h
    change ∀ z, eval (value B *ᵥ z) = shift b (eval z) at k
    change eval (value (A*B) *ᵥ z) = shift (a*b) (eval z)
    rw [value_mul, ← mulVec_mulVec, h, k]
    funext y
    simp [shift, mul_assoc]
  inv_mem' := by
    rintro ⟨A,a⟩ h z
    change ∀ z, eval (value A *ᵥ z) = shift a (eval z) at h
    change eval (value A⁻¹ *ᵥ z) = shift a⁻¹ (eval z)
    have he := h (value A⁻¹ *ᵥ z)
    rw [mulVec_mulVec, ← value_mul, mul_inv_cancel, value_one, one_mulVec] at he
    rw [he]
    funext x
    simp [shift]

def matrices : compatible K Q →* Mat K Q :=
  (MonoidHom.fst _ _).comp (compatible K Q).subtype

def permutation : compatible K Q →* Q :=
  (MonoidHom.snd _ _).comp (compatible K Q).subtype

theorem permutation_surjective : Function.Surjective (permutation (K := K) (Q := Q)) :=
  fun q => ⟨⟨(lift q,q),eval_lift q⟩,rfl⟩

theorem kernel_le [Nontrivial K] : (matrices (K := K) (Q := Q)).ker ≤ permutation.ker := by
  classical
  intro g hg
  have he (v : Q → K) : v = shift (permutation g) v := by
    have h := g.property (Pi.single v 1)
    change eval (value (matrices g) *ᵥ Pi.single v 1) = shift (permutation g) (eval _) at h
    rw [MonoidHom.mem_ker.mp hg, value_one, one_mulVec, eval_single] at h
    exact h
  rw [MonoidHom.mem_ker]
  by_contra hn
  obtain ⟨k,hk⟩ := exists_ne (1 : K)
  let v (x : Q) := if x = 1 then k else 1
  have hx := congrFun (he v) 1
  simp [shift, v, hn, hk] at hx

end TwoLink.Algebra.Triangular.Regular

namespace TwoLink.Algebra
open Triangular

/-- Integral unitriangular targets suffice to detect arbitrary finite
p-group images of a group with the given homological marking. -/
theorem detect_by_triangular {G Q : Type} [Group G] [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] {m : ℕ} {μ : Fin m → G}
    (hab : AbelianBasis μ) (h₂ : H2Zero G) (hq : IsPGroup p Q) (f : G →* Q) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (d : X → ℕ)
      (a : G →* UT d ℤ), a.ker ≤ f.ker := by
  classical
  let K := ModChar p
  have : Group.IsNilpotent Q := hq.isNilpotent
  have : Group.IsNilpotent (K ≀ᵣ Q) := (pgroup_wreath (pgroup_modChar p) hq).isNilpotent
  let X := Q → K
  let _ := Fintype.ofFinite X
  let M := Regular.compatible K Q
  let π : M →* Q := Regular.permutation
  choose s hs using (show Function.Surjective π from Regular.permutation_surjective)
  obtain ⟨g,hg⟩ := (nilpotent_eval hab h₂ M).surjective (fun i => s (f (μ i)))
  have he : π.comp g = f := by
    apply (nilpotent_eval hab h₂ Q).injective
    funext i
    change π (g (μ i)) = _
    rw [show g (μ i) = _ from congrFun hg i, hs]
  refine ⟨X, inferInstance, inferInstance, _, Regular.matrices.comp g, ?_⟩
  rw [← he]
  exact fun x hx => Regular.kernel_le (show g x ∈ Regular.matrices.ker from hx)

end TwoLink.Algebra
