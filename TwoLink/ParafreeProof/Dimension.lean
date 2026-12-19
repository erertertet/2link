module

public import TwoLink.ParafreeProof.Induce
public import TwoLink.ParafreeProof.Theorem

/-!
# Integral cohomological dimension

Induce the augmentation sequence of a free quotient to shift a
projective-dimension bound by one. For two finite covers of coprime
degrees the norm and augmentation exhibit the trivial representation
as a retract of the sum of the two induced representations.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace TwoLink.Algebra.Dimension

variable {G Q I : Type} [Group G] [Group Q]

/-- The auxiliary statement permits arbitrary projective abelian
coefficients. Free sums needed in the boundary sequence are included. -/
def Bound (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ A : Type, ∀ [AddCommGroup A] [Module.Projective ℤ A],
    HasProjectiveDimensionLE (Rep.trivial ℤ G A) n

theorem trivial [Subsingleton G] : Bound G 0 := by
  intro A _ _
  rw [← projective_iff_hasProjectiveDimensionLE_zero]
  constructor
  intro E B a q hq
  obtain ⟨b,hb⟩ := Module.projective_lifting_property q.hom.toLinearMap a.hom.toLinearMap
    ((Rep.epi_iff_surjective q).mp hq)
  refine ⟨Rep.ofHom ⟨b,fun g => ?_⟩,?_⟩
  · rw [Subsingleton.elim g 1,map_one,map_one]
    rfl
  · exact Rep.hom_ext (Representation.IntertwiningMap.ext hb)

theorem extension (e : FreeGroup I ≃* Q) (q : G →* Q)
    (hq : Function.Surjective q) {n : ℕ} (h : Bound q.ker n) : Bound G (n+1) := by
  intro A _ _
  have := (Orbit.ofQuot q hq).moduleRep_pd A (h A)
  apply (FreeBoundary.shortExact e A q hq).hasProjectiveDimensionLT_X₃ (n+1)
  · exact (Orbit.ofQuot q hq).moduleRep_pd (I →₀ A) (h (I →₀ A))
  · exact hasProjectiveDimensionLT_of_ge ((Orbit.ofQuot q hq).moduleRep A) (n+1) (n+2)
      (Nat.le_succ _)

theorem free (e : FreeGroup I ≃* G) : Bound G 1 := by
  have : Subsingleton (MonoidHom.id G).ker := by rw [MonoidHom.ker_id]; infer_instance
  exact extension e (MonoidHom.id G) Function.surjective_id trivial

theorem freeCyclic (h : FreeByCyclic G) : Bound G 2 := by
  obtain ⟨χ,sur,_,⟨e⟩⟩ := h
  exact extension (FreeGroup.mulEquivIntOfUnique (α := Unit)) χ sur (free e.symm)

lemma bezout {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m.Coprime n) (a : A) :
    m.gcdA n • (m • a) + m.gcdB n • (n • a) = a := by
  have he : (1:ℤ) = m * m.gcdA n + n * m.gcdB n := by
    simpa only [h.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab m n
  calc
    _ = ((m:ℤ)*m.gcdA n + (n:ℤ)*m.gcdB n) • a := by
      rw [add_smul,mul_comm _ (m.gcdA n),mul_comm _ (m.gcdB n),mul_smul,mul_smul,
        natCast_zsmul,natCast_zsmul]
    _ = _ := by rw [← he,one_smul]

theorem descend (S T : Subgroup G) [S.FiniteIndex] [T.FiniteIndex]
    (hc : S.index.Coprime T.index) {n : ℕ} (hs : Bound S n) (ht : Bound T n) : Bound G n := by
  intro A _ _
  let _ := Fintype.ofFinite (G ⧸ S)
  let _ := Fintype.ofFinite (G ⧸ T)
  let L := Orbit.cosets S
  let M := Orbit.cosets T
  have := L.moduleRep_pd A (hs A)
  have := M.moduleRep_pd A (ht A)
  let i := biprod.lift (L.norm A) (M.norm A)
  let r := biprod.desc (S.index.gcdA T.index • L.aug A) (S.index.gcdB T.index • M.aug A)
  have e : i ≫ r = 𝟙 _ := by
    rw [biprod.lift_desc,Preadditive.comp_zsmul,Preadditive.comp_zsmul,
      L.norm_aug,M.norm_aug,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card,← Subgroup.index_eq_card]
    exact bezout hc _
  exact (Retract.mk i r e).hasProjectiveDimensionLT _

theorem cover_pair (c : CoverPair G) : Bound G 2 := by
  obtain ⟨S,i,hi,_,_,_,_,D,_⟩ := c.two
  obtain ⟨T,j,hj,_,_,_,_,E,_⟩ := c.three
  have : S.FiniteIndex := ⟨hi ▸ pow_ne_zero _ (by decide)⟩
  have : T.FiniteIndex := ⟨hj ▸ pow_ne_zero _ (by decide)⟩
  apply descend S T _ (freeCyclic D.freeByCyclic) (freeCyclic E.freeByCyclic)
  rw [hi,hj]
  exact ((show Nat.Coprime 2 3 by decide).pow_left i).pow_right j

theorem bounded_resolution (h : Bound G 2) : CdLETwo G := TwoStep.bounded _ (h ℤ)

end TwoLink.Algebra.Dimension

namespace TwoLink.Algebra

variable (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
include jz os

theorem Parafree.cd {P : Type} [Group P] [Group.FG P] {m : ℕ} (h : Parafree m P) :
    CdLETwo P := by
  by_cases hm : 2 ≤ m
  · exact Dimension.bounded_resolution (Dimension.cover_pair (h.covers jz os hm))
  obtain ⟨e⟩ := h.small (by omega)
  have := Dimension.free e ℤ
  exact TwoStep.bounded _ (hasProjectiveDimensionLT_of_ge (Rep.trivial ℤ P ℤ) 2 3 (by decide))

/-- The strong parafree conjecture with the projective resolution convention
of the original TwoLink.SlicingGroup. -/
theorem strong_parafree : StrongParafree := by
  intro m P _ _ h
  exact ⟨(h.homology jz os).2.1,h.cd jz os⟩

/-- The full statement of Tursunbaev–Ignatev, Theorem 1.1, including the
normal p-power index clause for each individual prime. -/
theorem theorem_1_1 : StrongParafree ∧ PrimeFibering :=
  ⟨strong_parafree jz os,prime_fibering jz os⟩

end TwoLink.Algebra
