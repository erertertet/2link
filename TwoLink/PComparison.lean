module

public import TwoLink.WreathLift
public import TwoLink.Stallings

/-!
# Comparison with the free group in finite p-covers

The argument is given for a homomorphism, with no injectivity assumption.
It uses maps to finite p-groups in place of completed groups. We prove
both uniqueness and existence of extensions to a normal p-power cover.
This also applies to a further normal p-power cover inside that cover.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

variable {F P G K : Type} [Group F] [Group P] [Group G] [Group K] {p : ℕ}

/-- Precomposition gives a bijection on maps to each finite p-group. -/
def PComparison (p : ℕ) (j : F →* P) : Prop :=
  ∀ (L : Type) [Group L] [Finite L], IsPGroup p L →
    Function.Bijective (fun h : P →* L => h.comp j)

namespace PComparison

variable {j : F →* P}

theorem dense (h : PComparison p j) [Finite K] (hk : IsPGroup p K)
    (f : P →* K) (y : P) : ∃ x, f (j x) = f y := by
  let a := f.comp j
  obtain ⟨b,hb⟩ := (h _ (hk.to_subgroup a.range)).2 a.rangeRestrict
  have he : a.range.subtype.comp b = f := by
    apply (h K hk).1
    change (a.range.subtype.comp b).comp j = a
    rw [MonoidHom.comp_assoc, show b.comp j = _ from hb]
    rfl
  have hy : f y ∈ a.range := DFunLike.congr_fun he y ▸ (b y).property
  exact hy

theorem onto (h : PComparison p j) [Finite K] (hk : IsPGroup p K)
    (f : P →* K) (hf : Function.Surjective f) : Function.Surjective (f.comp j) := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact h.dense hk f x

/-- The cover comparison. The subgroup on the free side is a preimage. -/
theorem cover [Fact p.Prime] (h : PComparison p j)
    (W : Subgroup P) [W.Normal] [W.FiniteIndex] (hw : IsPGroup p (P ⧸ W)) :
    PComparison p (j.subgroupComap W) := by
  let q := QuotientGroup.mk' W
  have hq := QuotientGroup.mk'_surjective W
  have hW (y : P) : q y = 1 ↔ y ∈ W := QuotientGroup.eq_one_iff _
  intro L _ _ hl
  constructor
  · intro a b hab
    obtain ⟨M,hM,he⟩ := wreath_lift q hq hW (a.prod b)
    apply MonoidHom.ext
    intro w
    obtain ⟨x,hx⟩ := h.dense (pgroup_wreath (pgroup_prod hl hl) hw) M w
    have hxw : j x ∈ W := (hW _).mp (by
      rw [← hM, hx, hM]
      exact (hW _).mpr w.property)
    let u : W.comap j := ⟨x,hxw⟩
    have hp : (a.prod b) (j.subgroupComap W u) = (a.prod b) w :=
      (he _).symm.trans ((congrArg (fun r => r.left 1) hx).trans (he w))
    exact (congrArg Prod.fst hp).symm.trans
      ((DFunLike.congr_fun hab u).trans (congrArg Prod.snd hp))
  · intro a
    have hq' : Function.Surjective (q.comp j) := h.onto hw q hq
    have hW' (x : F) : (q.comp j) x = 1 ↔ x ∈ W.comap j := hW _
    obtain ⟨M,hM,he⟩ := wreath_lift (q.comp j) hq' hW' a
    obtain ⟨N,hN⟩ := (h _ (pgroup_wreath hl hw)).2 M
    have hN' : RegularWreathProduct.rightHom.comp N = q := by
      apply (h _ hw).1
      change (RegularWreathProduct.rightHom.comp N).comp j = q.comp j
      rw [MonoidHom.comp_assoc, show N.comp j = M from hN]
      exact MonoidHom.ext hM
    refine ⟨wreath_restrict q W hW N (DFunLike.congr_fun hN'), MonoidHom.ext fun u => ?_⟩
    change (N (j u)).left 1 = a u
    rw [show N (j u) = M u from DFunLike.congr_fun hN _, he]

theorem cover_pow [Fact p.Prime] (h : PComparison p j) (W : Subgroup P)
    [W.Normal] {r : ℕ} (hw : W.index = p^r) : PComparison p (j.subgroupComap W) := by
  have : W.FiniteIndex := ⟨hw ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.cover W (IsPGroup.of_card (n := r) hw)

end PComparison

/-- The marked map into the residual quotient. -/
def meridianMap {m : ℕ} (μ : Fin m → G) : FreeGroup (Fin m) →* ResidualQuotient G :=
  (QuotientGroup.mk' (residual G)).comp (FreeGroup.lift μ)

theorem compare_meridians [Fact p.Prime] {m : ℕ} {μ : Fin m → G}
    (hab : AbelianBasis μ) (h₂ : H2Zero G) : PComparison p (meridianMap μ) := by
  intro K _ _ hk
  have := hk.isNilpotent
  let q := QuotientGroup.mk' (residual G)
  constructor
  · intro f g he
    have he' : f.comp q = g.comp q := by
      apply (nilpotent_eval hab h₂ K).1
      funext i
      have hx := DFunLike.congr_fun he (FreeGroup.of i)
      change f (q (FreeGroup.lift μ (FreeGroup.of i))) = g (q (FreeGroup.lift μ (FreeGroup.of i))) at hx
      rw [FreeGroup.lift_apply_of] at hx
      exact hx
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (residual G) y
    exact DFunLike.congr_fun he' x
  · intro a
    obtain ⟨f,hf⟩ := (nilpotent_eval hab h₂ K).2 (fun i => a (FreeGroup.of i))
    obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hk.isNilpotent
    have hker : residual G ≤ f.ker := by
      apply (residual_le G n).trans
      intro x hx
      change f x = 1
      rw [← factorAt_apply f hn x, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
    refine ⟨QuotientGroup.lift _ f hker, FreeGroup.ext_hom _ _ ?_⟩
    intro i
    change f (FreeGroup.lift μ (FreeGroup.of i)) = a _
    rw [FreeGroup.lift_apply_of]
    exact congrFun hf i

end TwoLink.Algebra
