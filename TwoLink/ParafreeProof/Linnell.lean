module

public import TwoLink.ParafreeProof.Novikov
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# RFRS towers and universal Linnell division rings

We state the published existence and universality result over prime
fields. Only the full-rank case of the rank inequality is needed.
The general one-prime argument accepts this input. The slicing route
constructs a Linnell realization directly for the common quotient.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

/-- An RFRS witness in the standard single-chain formulation.
The rational derived subgroup is the preimage of the torsion in
the abelianization. -/
structure RFRS (G : Type) [Group G] where
  H : ℕ → Subgroup G
  start : H 0 = ⊤
  normal : ∀ n, (H n).Normal
  finite : ∀ n, (H n).FiniteIndex
  down : ∀ n, H (n+1) ≤ H n
  separating : ∀ g : G, (∀ n, g ∈ H n) → g = 1
  rational : ∀ n (g : H n) (k : ℕ), k ≠ 0 →
    g^k ∈ commutator (H n) → (g : G) ∈ H (n+1)

attribute [instance] RFRS.normal RFRS.finite

namespace Published

open Fox

variable {p : ℕ} {G I D : Type} [Group G] [DivisionRing D]

/-- The coefficient map and group action specifying a map of k[G] into D.
For the prime field the centrality condition is automatic. -/
structure Realization (p : ℕ) (G D : Type) [Group G] [DivisionRing D] where
  k : ZMod p →+* D
  ρ : G →* D
  commute : ∀ c g, Commute (k c) (ρ g)

namespace Realization

variable (r : Realization p G D)

def divClosure (B : Subgroup G) : Subfield D :=
  Subfield.closure (Set.range r.k ∪ r.ρ '' (B : Set G))

/-- Okun and Schreve, §3. Cosets are B g, so the distinctness
condition uses gᵢ gⱼ⁻¹. The case B = 1 includes faithfulness on k[G]. -/
structure Linnell : Prop where
  generated : r.divClosure ⊤ = ⊤
  independent : ∀ (B : Subgroup G) (n : ℕ) (g : Fin n → G) (a : Fin n → D),
    (∀ i j, g i * (g j)⁻¹ ∈ B → i = j) → (∀ i, a i ∈ r.divClosure B) →
    (∑ i, a i * r.ρ (g i)) = 0 → ∀ i, a i = 0

def matrix [DecidableEq I] (A : Block p G I) : Matrix I I D :=
  Matrix.of fun i j => (A i).sum fun e c => if e.2 = j then r.k c * r.ρ e.1 else 0

/-- Square, full-rank case of the universal matrix rank inequality. -/
def Universal : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Block p G I)
    (E : Type) [DivisionRing E] (r' : Realization p G E),
    IsUnit (r'.matrix A) → IsUnit (r.matrix A)

end Realization

/-- Jaikin-Zapirain, *The universality of Hughes-free division rings*,
Corollary 1.3 for RFRS groups, with the equivalent Linnell condition
as recalled by Okun–Schreve, §3. -/
def JaikinZapirain : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], RFRS G →
    ∀ (p : ℕ) [Fact p.Prime], ∃ (D : Type) (_ : DivisionRing D)
      (r : Realization p G D), r.Linnell ∧ r.Universal

end Published
end TwoLink.Algebra
