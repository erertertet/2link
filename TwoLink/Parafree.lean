module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The residually nilpotent quotient used in Cochran's slicing criterion

Index `n` denotes γ_{n+1} in the convention γ₁(G) = G.
All groups below are discrete. In particular `ResidualQuotient G` is the image of
G in its nilpotent completion, obtained by dividing out the intersection.
-/

@[expose] public section

namespace TwoLink.Algebra

variable (G : Type) [Group G]

/-- The (n+1)st lower central subgroup, with γ₁ = G. -/
abbrev series (n : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries n

/-- The largest quotient of nilpotency class at most n. -/
abbrev NilQuot (n : ℕ) := G ⧸ series G n

/-- The nilpotent residual, also called γω. -/
def residual : Subgroup G := ⨅ n : ℕ, series G n

instance normal_residual : (residual G).Normal := by
  unfold residual
  infer_instance

abbrev ResidualQuotient := G ⧸ residual G

/-- Parafreeness of rank m in terms of the lower central quotients. -/
def Parafree (m : ℕ) (P : Type) [Group P] : Prop :=
  residual P = ⊥ ∧ ∀ n : ℕ, Nonempty (NilQuot (FreeGroup (Fin m)) n ≃* NilQuot P n)

theorem residual_le (n : ℕ) : residual G ≤ series G n := iInf_le _ n

variable {G} {P : Type} [Group P]

theorem map_series {f : G →* P} (hf : Function.Surjective f) (n : ℕ) :
    (series G n).map f = series P n := by
  rw [series, Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ hf]

theorem normal_generators_map {m : ℕ} {μ : Fin m → G}
    (hμ : Subgroup.normalClosure (Set.range μ) = ⊤)
    {f : G →* P} (hf : Function.Surjective f) :
    Subgroup.normalClosure (Set.range (f ∘ μ)) = ⊤ := by
  rw [Set.range_comp, ← Subgroup.map_normalClosure _ _ hf, hμ,
    Subgroup.map_top_of_surjective _ hf]

variable (G)

theorem series_nilQuot (n : ℕ) : series (NilQuot G n) n = ⊥ := by
  rw [← map_series (QuotientGroup.mk'_surjective (series G n)) n,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

theorem nilQuot_nilpotent (n : ℕ) : Group.IsNilpotent (NilQuot G n) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n, series_nilQuot G n⟩

theorem comap_series_residual (n : ℕ) :
    (series (ResidualQuotient G) n).comap (QuotientGroup.mk' (residual G)) =
    series G n := by
  rw [← map_series (QuotientGroup.mk'_surjective (residual G)) n,
    Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (residual_le G n)]

/-- Dividing by γω kills precisely the obstruction to residual nilpotence. -/
theorem residual_quotient_eq_bot : residual (ResidualQuotient G) = ⊥ := by
  have h : (residual (ResidualQuotient G)).comap (QuotientGroup.mk' (residual G)) =
      residual G := by
    exact (Subgroup.comap_iInf (QuotientGroup.mk' (residual G))
      (series (ResidualQuotient G))).trans (iInf_congr (comap_series_residual G))
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (residual G) y
  exact (QuotientGroup.eq_one_iff g).mpr (h ▸
    (show g ∈ (residual (ResidualQuotient G)).comap (QuotientGroup.mk' (residual G)) from hy))

/-- Every finite stage is unchanged, by the third isomorphism theorem. -/
noncomputable def residualStageEquiv (n : ℕ) :
    NilQuot (ResidualQuotient G) n ≃* NilQuot G n :=
  (QuotientGroup.quotientMulEquivOfEq
    (map_series (QuotientGroup.mk'_surjective (residual G)) n).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient (residual G) (series G n) (residual_le G n))

theorem parafree_residual_quotient {m : ℕ}
    (h : ∀ n : ℕ, Nonempty (NilQuot (FreeGroup (Fin m)) n ≃* NilQuot G n)) :
    Parafree m (ResidualQuotient G) := by
  refine ⟨residual_quotient_eq_bot G, fun n => ?_⟩
  obtain ⟨e⟩ := h n
  exact ⟨e.trans (residualStageEquiv G n).symm⟩

theorem Parafree.abelianization {m : ℕ} (h : Parafree m P) :
    Nonempty (Group.Abelianization (FreeGroup (Fin m)) ≃* Group.Abelianization P) :=
  h.2 1

end TwoLink.Algebra
