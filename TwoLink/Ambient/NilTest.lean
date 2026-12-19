module

public import TwoLink.SlicingGroup

/-!
# The marked nilpotent test

The domain is the free group on the *specified* tuple. An isomorphism of
abstract quotients is insufficient for the geometric applications. The
necessity argument uses no vanishing hypothesis on H₂ of the link group.
As in TwoLink.Parafree, index n means quotient by γ_(n+1), so n = 0 is harmless.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra
open Subgroup (center)

variable {G H K : Type} [Group G] [Group H] [Group K] {m : ℕ} {μ : Fin m → G}

/-- The map on the quotient by γ_(n+1) induced by the tuple. -/
def stage (μ : Fin m → G) (n : ℕ) :
    NilQuot (FreeGroup (Fin m)) n →* NilQuot G n :=
  factorAt ((QuotientGroup.mk' (series G n)).comp (FreeGroup.lift μ)) (series_nilQuot G n)

theorem stage_mk (μ : Fin m → G) (n : ℕ) (w : FreeGroup (Fin m)) :
    stage μ n (QuotientGroup.mk' (series _ n) w) =
      QuotientGroup.mk' (series G n) (FreeGroup.lift μ w) := rfl

/-- The condition in Theorems C and D. -/
def NilTest (μ : Fin m → G) : Prop := ∀ n, Function.Bijective (stage μ n)

theorem NilTest.basis (h : NilTest μ) : AbelianBasis μ := h 1

/-- H₁ generation gives uniqueness of extensions to nilpotent targets.
Use just the injective part of the universal property of the abelianization. -/
theorem nil_ext (hμ : AbelianBasis μ) [Group.IsNilpotent K]
    (f g : G →* K) (he : ∀ i, f (μ i) = g (μ i)) : f = g := by
  revert f g
  apply Group.nilpotent_center_quotient_ind
    (P := fun H _ _ => ∀ f g : G →* H, (∀ i, f (μ i) = g (μ i)) → f = g) K
  · intro H _ _ f g _
    exact MonoidHom.ext fun _ => Subsingleton.elim _ _
  · intro H _ _ ih f g he
    let _ := centerCommGroup H
    let π := QuotientGroup.mk' (center H)
    have hep : π.comp f = π.comp g := ih _ _ fun i => congrArg π (he i)
    obtain ⟨δ,hδ⟩ := central_difference f g hep
    have hone : δ = 1 := by
      apply (hμ.eval (center H)).1
      funext i
      apply Subtype.ext
      apply mul_right_cancel (b := g (μ i))
      change (δ (μ i) : H) * g (μ i) = 1 * g (μ i)
      rw [hδ, one_mul, he]
    apply MonoidHom.ext
    intro x
    rw [← hδ x, hone]
    exact one_mul _

/-- A homomorphism into a nilpotent group which detects equality of maps
out to nilpotent groups is onto. Induct modulo the center. The intermediate
image is normal since every element differs from an image by a central one. -/
theorem nil_surj [Group.IsNilpotent H] (u : G →* H)
    (hu : ∀ (K : Type) [Group K] [Group.IsNilpotent K] (f g : H →* K),
      f.comp u = g.comp u → f = g) : Function.Surjective u := by
  revert u
  apply Group.nilpotent_center_quotient_ind
    (P := fun A _ _ => ∀ u : G →* A,
      (∀ (B : Type) [Group B] [Group.IsNilpotent B] (f g : A →* B),
        f.comp u = g.comp u → f = g) → Function.Surjective u) H
  · intro A _ _ u _ x
    exact ⟨1, Subsingleton.elim _ _⟩
  · intro A _ _ ih u hu
    let q := QuotientGroup.mk' (center A)
    have hq : Function.Surjective (q.comp u) := by
      apply ih
      intro B _ _ f g he
      have h := hu B (f.comp q) (g.comp q) he
      apply MonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center A) y
      exact DFunLike.congr_fun h x
    have hn : u.range.Normal := by
      constructor
      intro y hy x
      obtain ⟨a,ha⟩ := hq (q x)
      have hc := Subgroup.mem_center_iff.mp
        (QuotientGroup.eq_iff_div_mem (N := center A) (x := x) (y := u a) |>.mp ha.symm)
      have hz : x * y * x⁻¹ = u a * y * (u a)⁻¹ := by
        calc
          _ = (x / u a) * (u a * y * (u a)⁻¹) * (x / u a)⁻¹ := by simp only [div_eq_mul_inv]; group
          _ = _ := by rw [← hc, mul_inv_cancel_right]
      rw [hz]
      exact u.range.mul_mem (u.range.mul_mem (MonoidHom.mem_range.mpr ⟨a,rfl⟩) hy)
        (u.range.inv_mem (MonoidHom.mem_range.mpr ⟨a,rfl⟩))
    let p := QuotientGroup.mk' u.range
    have hp : p = 1 := by
      apply hu _
      apply MonoidHom.ext
      intro a
      exact (QuotientGroup.eq_one_iff (u a)).mpr (MonoidHom.mem_range.mpr ⟨a,rfl⟩)
    intro x
    exact MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff x).mp (DFunLike.congr_fun hp x))

/-- Surjectivity on every lower central quotient costs only the condition in degree one. -/
theorem stage_surjective (hμ : AbelianBasis μ) (n : ℕ) :
    Function.Surjective (stage μ n) := by
  let _ := nilQuot_nilpotent G n
  apply nil_surj
  intro K _ _ f g he
  let p := QuotientGroup.mk' (series G n)
  have e : f.comp p = g.comp p := by
    apply nil_ext hμ
    intro i
    have a := DFunLike.congr_fun he
      (QuotientGroup.mk' (series (FreeGroup (Fin m)) n) (FreeGroup.of i))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, stage_mk, FreeGroup.lift_apply_of] at a
    exact a
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (series G n) y
  exact DFunLike.congr_fun e x

/-- To test injectivity it suffices to detect words in arbitrary targets
of the prescribed class. -/
theorem test_of_separation (hμ : AbelianBasis μ)
    (h : ∀ n (w : FreeGroup (Fin m)), w ∉ series _ n →
      FreeGroup.lift μ w ∉ series G n) : NilTest μ := by
  intro n
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp ?_), stage_surjective hμ n⟩
  intro y hy
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (series (FreeGroup (Fin m)) n) y
  apply (QuotientGroup.eq_one_iff w).mpr
  by_contra hw
  exact h n w hw ((QuotientGroup.eq_one_iff (FreeGroup.lift μ w)).mp hy)

/-- A homomorphism to an H₂-acyclic target marked on H₁ gives the necessary
condition. In particular the inclusion into the ball exterior need not be onto. -/
theorem test_of_target (hμ : AbelianBasis μ) (φ : G →* H)
    (ha : AbelianBasis (φ ∘ μ)) (h₂ : H2Zero H) : NilTest μ := by
  apply test_of_separation hμ
  intro n w hw he
  let F := FreeGroup (Fin m)
  let p := QuotientGroup.mk' (series F n)
  let _ := nilQuot_nilpotent F n
  obtain ⟨k,hk⟩ := (nilpotent_eval ha h₂ (NilQuot F n)).2 (fun i => p (FreeGroup.of i))
  have e : (k.comp φ).comp (FreeGroup.lift μ) = p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact congrFun hk i
  apply hw
  apply (QuotientGroup.eq_one_iff w).mp
  change p w = 1
  rw [← e, MonoidHom.comp_apply, ← factorAt_apply (k.comp φ) (series_nilQuot F n),
    QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr he, map_one]

theorem test_of_homology (hμ : AbelianBasis μ) (h₂ : H2Zero G) : NilTest μ :=
  test_of_target hμ (MonoidHom.id G) hμ h₂

theorem NilTest.parafree (h : NilTest μ) : Parafree m (ResidualQuotient G) :=
  parafree_residual_quotient G fun n => ⟨MulEquiv.ofBijective _ (h n)⟩

end TwoLink.Ambient
