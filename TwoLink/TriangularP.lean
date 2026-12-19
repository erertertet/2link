module

public import TwoLink.Unitriangular
public import TwoLink.ResidualP

/-!
# Finite quotients of integral unitriangular groups

The entries strictly below the height of the column parameterize all
group elements independently. In particular, reduction modulo p^k gives
a finite p-group and these reductions detect all nonidentity elements.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra.Triangular

variable {X R S : Type} [Fintype X] [DecidableEq X] [Ring R] [Ring S] {d : X → ℕ}

def value (u : UT d R) : Matrix X X R := (u.val : Matrix X X R)

lemma value_injective : Function.Injective (value (d := d) (R := R)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

@[simp] lemma value_one : value (1 : UT d R) = 1 := rfl
@[simp] lemma value_mul (u v : UT d R) : value (u*v) = value u * value v := rfl
@[simp] lemma value_element (A : Matrix X X R) (ha : Low d 1 A) :
    value (element A ha) = 1 + A := rfl

abbrev Positions (d : X → ℕ) := { z : X × X // d z.1 < d z.2 }

def fill (x : Positions d → R) : Matrix X X R :=
  Matrix.of fun i j => if h : d i < d j then x ⟨(i,j),h⟩ else 0

omit [Fintype X] [DecidableEq X] in
lemma low_fill (x : Positions d → R) : Low d 1 (fill x) := by
  intro i j h
  simp [fill, show ¬ d i < d j by omega]

def entries (d : X → ℕ) (R : Type) [Ring R] : UT d R ≃ (Positions d → R) where
  toFun u a := (value u - 1) a.val.1 a.val.2
  invFun x := element _ (low_fill x)
  left_inv u := by
    apply value_injective
    rw [value_element]
    suffices h : fill (d := d) (fun a => (value u - 1) a.val.1 a.val.2) = value u - 1 by
      rw [h, add_sub_cancel]
    ext i j
    by_cases hij : d i < d j
    · simp [fill, hij]
    · have hh : Low d 1 (value u - 1) := u.property
      rw [hh i j (by omega)]
      simp [fill,hij]
  right_inv x := by
    funext a
    change (value (element _ (low_fill x)) - 1) a.val.1 a.val.2 = x a
    rw [value_element, add_sub_cancel_left]
    rcases a with ⟨⟨i,j⟩,h⟩
    simp [fill,h]

theorem card_ut (d : X → ℕ) (R : Type) [Ring R] :
    Nat.card (UT d R) = Nat.card R ^ Nat.card (Positions d) := by
  rw [Nat.card_congr (entries d R), Nat.card_fun]

theorem pgroup (d : X → ℕ) (p e : ℕ) : IsPGroup p (UT d (ZMod (p^e))) :=
  IsPGroup.of_card (n := e * Nat.card (Positions d))
    (by rw [card_ut, Nat.card_zmod, pow_mul])

def changeRing (d : X → ℕ) (f : R →+* S) : UT d R →* UT d S :=
  ((Units.map f.mapMatrix.toMonoidHom).comp (UT d R).subtype).codRestrict (UT d S) (by
    intro x
    change Low d 1 (f.mapMatrix (value x) - 1)
    rw [← map_one f.mapMatrix, ← map_sub]
    have hx : Low d 1 (value x - 1) := x.property
    intro i j hij
    change f ((value x - 1) i j) = 0
    rw [hx i j hij, map_zero])

theorem value_changeRing (f : R →+* S) (x : UT d R) :
    value (changeRing d f x) = f.mapMatrix (value x) := rfl

theorem residuallyP (d : X → ℕ) (p : ℕ) [Fact p.Prime] : ResiduallyP p (UT d ℤ) := by
  intro u hu
  have hmat : value u - 1 ≠ 0 := fun h => hu (value_injective (sub_eq_zero.mp h))
  obtain ⟨i,j,hij⟩ : ∃ i j, (value u - 1) i j ≠ 0 := by
    by_contra! h
    exact hmat (Matrix.ext fun i j => h i j)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt ((value u - 1) i j).natAbs
    (Fact.out : p.Prime).one_lt
  let f := Int.castRingHom (ZMod (p^e))
  have : Finite (UT d (ZMod (p^e))) := Finite.of_injective _ value_injective
  refine ⟨_, inferInstance, inferInstance, pgroup d p e, changeRing d f, ?_⟩
  intro h
  have hzero : f.mapMatrix (value u - 1) = 0 := by
    rw [map_sub, ← value_changeRing, h, value_one, map_one, sub_self]
  have hd : ((p^e : ℕ) : ℤ) ∣ (value u - 1) i j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun A => A i j) hzero)
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  exact (not_le.mpr he) (Nat.le_of_dvd (Int.natAbs_pos.mpr hij) hd')

end TwoLink.Algebra.Triangular
