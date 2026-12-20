module

public import TwoLink.External.MilnorCoinvariants
public import TwoLink.External.Complement
public import TwoLink.External.OSProof
public import TwoLink.ParafreeProof.Slice

/-!
# The integral homology of the classifying space

Use the projective resolution on the singular chains of the total space
to transport vanishing of group homology to vanishing of singular homology.
For the prime quotient of a link group this works in every degree above one.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open CategoryTheory CategoryTheory.Limits Singular TwoLink.Algebra

variable (P : Type) [Group P]

abbrev quotientComplex := (complex P).coinvariantsTensorObj (coeff P)

lemma quotient_d (n : ℕ) :
    (quotientComplex P).d (n+1) n = (orbitFunctor P).map (diff P n) := by
  change (orbitFunctor P).map ((complex P).d (n+1) n) = _
  exact congrArg (fun f => (orbitFunctor P).map f) (boundary P n)

theorem orbit_exact (n : ℕ) (h : Subsingleton (groupHomology (coeff P) (n+1))) :
    ∀ c : Orbit P (n+1), ((orbitFunctor P).map (diff P n)).hom c = 0 →
      ∃ b : Orbit P (n+2), ((orbitFunctor P).map (diff P (n+1))).hom b = c := by
  have hz : IsZero ((quotientComplex P).homology (n+1)) :=
    IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr h)
      (groupHomologyIso (coeff P) (n+1) (resolution P)).symm
  have hx := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hz
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)] at hx
  simp only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',quotient_d] at hx
  exact (ShortComplex.moduleCat_exact_iff _).mp hx

theorem vanishing (n : ℕ) (h : Subsingleton (groupHomology (coeff P) (n+1))) :
    Subsingleton (Ambient.H (n+1) (Base P)) := by
  have hz (a : Ambient.H (n+1) (Base P)) : a = 0 := by
    obtain ⟨c,rfl⟩ := classOf_surjective n a
    apply (class_zero_iff c).mpr
    let z := (orbitEquiv P (n+1)).symm c.val
    have he : orbitEquiv P (n+1) z = c.val := AddEquiv.apply_symm_apply _ _
    have hd : ((orbitFunctor P).map (diff P n)).hom z = 0 := by
      apply (orbitEquiv P n).injective
      rw [orbit_diff,he,map_zero]
      exact c.property
    obtain ⟨b,hb⟩ := orbit_exact P n h z hd
    exact ⟨orbitEquiv P (n+2) b,by rw [← orbit_diff,hb,he]⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem prime_vanishing {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) (x : L.Complement)
    (n : ℕ) : Subsingleton (Ambient.H (n+2) (Base (PrimeQuotient (L.LinkGroup x)))) := by
  have g := linkGroup_meridional hm L x
  let _ := g.fg
  obtain ⟨μ,_,hab⟩ := g.generators
  obtain ⟨_,h₂,high⟩ :=
    (prime_covers_of_expansion Published.okunSchreve hm hab g.h₂).consequences
  apply vanishing _ (n+1)
  cases n with
  | zero => exact h₂
  | succ k => exact high ℤ k

end TwoLink.External.Milnor
