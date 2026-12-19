module

public import TwoLink.CentralLift
public import TwoLink.Parafree

/-!
# The free-source case of integral Stallings

If G has free abelianization on a tuple μ and H₂(G, ℤ) = 0, maps of that
tuple to nilpotent groups extend uniquely. This suffices to identify each
lower central quotient with that of the free group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

open Subgroup (center)

variable {G H : Type} [Group G] [Group H] {m : ℕ} {μ : Fin m → G}

/-- Two maps that agree modulo the center differ by a central homomorphism. -/
theorem central_difference (f g : G →* H)
    (he : (QuotientGroup.mk' (center H)).comp f = (QuotientGroup.mk' (center H)).comp g) :
    ∃ δ : G →* center H, ∀ x, (δ x : H) * g x = f x := by
  let d (x : G) : center H := ⟨f x / g x, QuotientGroup.eq_iff_div_mem.mp
    (DFunLike.congr_fun he x)⟩
  have hd (x : G) : (d x : H) * g x = f x := div_mul_cancel _ _
  have hm (x y : G) : d (x*y) = d x * d y := by
    apply Subtype.ext
    apply mul_right_cancel (b := g (x*y))
    rw [hd, map_mul, map_mul, ← central_product, hd, hd]
  exact ⟨MonoidHom.mk' d hm, hd⟩

/-- A basis in degree one is a free generating tuple for maps to every
nilpotent target when the second integral homology vanishes. -/
theorem nilpotent_eval (hμ : AbelianBasis μ) (h : H2Zero G)
    (K : Type) [Group K] [Group.IsNilpotent K] :
    Function.Bijective (fun f : G →* K => fun i => f (μ i)) := by
  apply Group.nilpotent_center_quotient_ind
    (P := fun H _ _ => Function.Bijective (fun f : G →* H => fun i => f (μ i))) K
  · intro H _ _
    exact ⟨fun _ _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _,
      fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  · intro H _ _ ih
    let _ := centerCommGroup H
    let π := QuotientGroup.mk' (center H)
    constructor
    · intro f g he
      have hep : π.comp f = π.comp g := ih.1 (funext fun i => congrArg π (congrFun he i))
      obtain ⟨δ,hδ⟩ := central_difference f g hep
      have hone : δ = 1 := by
        apply (hμ.eval (center H)).1
        funext i
        apply Subtype.ext
        apply mul_right_cancel (b := g (μ i))
        change (δ (μ i) : H) * g (μ i) = 1 * g (μ i)
        rw [hδ, one_mul]
        exact congrFun he i
      apply MonoidHom.ext
      intro x
      rw [← hδ x, hone]
      exact one_mul _
    · intro v
      obtain ⟨q, hq⟩ := ih.2 (π ∘ v)
      obtain ⟨F,hF⟩ := lift_center hμ h q
      let a (i : Fin m) : center H := ⟨v i / F (μ i), QuotientGroup.eq_iff_div_mem.mp
        ((congrFun hq i).symm.trans (hF (μ i)).symm)⟩
      obtain ⟨δ,hδ⟩ := (hμ.eval (center H)).2 a
      let g (x : G) : H := δ x * F x
      have hg (x y : G) : g (x*y) = g x * g y := by
        unfold g
        rw [map_mul, map_mul, central_product]
      refine ⟨MonoidHom.mk' g hg, funext fun i => ?_⟩
      change (δ (μ i) : H) * F (μ i) = v i
      rw [show δ (μ i) = a i from congrFun hδ i]
      exact div_mul_cancel _ _

/-- A homomorphism into a group of class ≤ n factors through the nth stage. -/
def factorAt {n : ℕ} (f : G →* H) (hn : series H n = ⊥) : NilQuot G n →* H :=
  QuotientGroup.lift (series G n) f (by
    apply (Subgroup.map_eq_bot_iff _).mp
    rw [series, Subgroup.map_lowerCentralSeries]
    apply le_bot_iff.mp
    exact (Subgroup.lowerCentralSeries_mono n (show Subgroup.map f ⊤ ≤ ⊤ from le_top)).trans
      (le_of_eq hn))

theorem factorAt_apply {n : ℕ} (f : G →* H) (hn : series H n = ⊥) (x : G) :
    factorAt f hn (QuotientGroup.mk' (series G n) x) = f x := rfl

/-- Stallings' conclusion in the case needed here. -/
theorem free_nilpotent_quotients (hμ : AbelianBasis μ) (h : H2Zero G) (n : ℕ) :
    Nonempty (NilQuot (FreeGroup (Fin m)) n ≃* NilQuot G n) := by
  let F := FreeGroup (Fin m)
  let p := QuotientGroup.mk' (series F n)
  let q := QuotientGroup.mk' (series G n)
  let j : F →* G := FreeGroup.lift μ
  let _ := nilQuot_nilpotent F n
  let _ := nilQuot_nilpotent G n
  obtain ⟨k,hk⟩ := (nilpotent_eval hμ h (NilQuot F n)).2 (fun i => p (FreeGroup.of i))
  let u := factorAt (q.comp j) (series_nilQuot G n)
  let v := factorAt k (series_nilQuot F n)
  have hu (i : Fin m) : u (p (FreeGroup.of i)) = q (μ i) :=
    congrArg q (FreeGroup.lift_apply_of (f := μ) (x := i))
  have hv (i : Fin m) : v (q (μ i)) = p (FreeGroup.of i) := congrFun hk i
  have hl : (v.comp u).comp p = p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hu, hv]
  have hr : (u.comp v).comp q = q := by
    apply (nilpotent_eval hμ h (NilQuot G n)).1
    funext i
    change u (v (q (μ i))) = q (μ i)
    rw [hv, hu]
  refine ⟨{ u with invFun := v, left_inv := ?_, right_inv := ?_ }⟩
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (series F n) y
    exact DFunLike.congr_fun hl x
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (series G n) y
    exact DFunLike.congr_fun hr x

/-- The particular parafree group that will receive the complement group. -/
theorem parafree_of_homology (hμ : AbelianBasis μ) (h : H2Zero G) :
    Parafree m (ResidualQuotient G) :=
  parafree_residual_quotient G (free_nilpotent_quotients hμ h)

end TwoLink.Algebra
