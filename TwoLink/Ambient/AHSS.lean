module

public import TwoLink.Ambient.Targets

/-!
# Detection in degree four of the twisted bordism theory

This module isolates the algebra of the relative Atiyah-Hirzebruch spectral
sequence. The filtration is indexed 0 through 5, with successive quotients
subquotients of the five E² terms. The E² terms are not assumed to vanish.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Bordism

open TwoLink.Algebra

/-- The elementary exact-sequence argument between two known maps. -/
structure Window {A B D E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup E] (u : A →+ B) (v : D →+ E) (C : Type) [AddCommGroup C] where
  into : B →+ C
  out : C →+ D
  zero : ∀ x, into (u x) = 0
  exact_mid : ∀ y, out y = 0 → ∃ z, into z = y
  zero' : ∀ y, v (out y) = 0

theorem Window.vanish {A B C D E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] {u : A →+ B} {v : D →+ E}
    (w : Window u v C) (hu : Function.Surjective u) (hv : Function.Injective v) :
    Subsingleton C := by
  have h (y : C) : y = 0 := by
    obtain ⟨z,rfl⟩ := w.exact_mid y (hv ((w.zero' y).trans (map_zero v).symm))
    obtain ⟨x,rfl⟩ := hu z
    exact w.zero _
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- A subquotient presentation suffices. It need not be canonical. -/
structure Factor (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  cycles : AddSubgroup A
  map : cycles →+ B
  onto : Function.Surjective map

theorem Factor.vanish {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : Factor A B) (h : Subsingleton A) : Subsingleton B := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := f.onto x
  obtain ⟨b,rfl⟩ := f.onto y
  exact congrArg f.map (Subtype.ext (h.elim _ _))

/-- A connective spectral sequence converging in total degree four. -/
structure Filtration (R : Type) [AddCommGroup R] (page : Fin 5 → Type)
    [∀ i, AddCommGroup (page i)] where
  layer : ℕ → AddSubgroup R
  start : layer 0 = ⊥
  finish : layer 5 = ⊤
  limit : Fin 5 → Type
  [add : ∀ i, AddCommGroup (limit i)]
  subquotient : ∀ i, Factor (page i) (limit i)
  edge : ∀ i : Fin 5, layer (i.val+1) →+ limit i
  exact : ∀ (i : Fin 5) (x : layer (i.val+1)), edge i x = 0 → x.val ∈ layer i.val

attribute [instance] Filtration.add

theorem Filtration.vanish {R : Type} [AddCommGroup R] {page : Fin 5 → Type}
    [∀ i, AddCommGroup (page i)] (s : Filtration R page)
    (h : ∀ i, Subsingleton (page i)) : Subsingleton R := by
  have zero (n : ℕ) (hn : n ≤ 5) : s.layer n = ⊥ := by
    induction n with
    | zero => exact s.start
    | succ n ih =>
      let i : Fin 5 := ⟨n,hn⟩
      have hs := (s.subquotient i).vanish (h i)
      apply le_bot_iff.mp
      intro a ha
      have e := s.exact i ⟨a,ha⟩ (hs.elim _ _)
      change a ∈ s.layer n at e
      rwa [ih (by omega)] at e
  have h0 : (⊤ : AddSubgroup R) = ⊥ := s.finish.symm.trans (zero 5 le_rfl)
  exact ⟨fun x y => sub_eq_zero.mp (show x-y ∈ (⊥ : AddSubgroup R) from h0 ▸
    (show x-y ∈ (⊤ : AddSubgroup R) from trivial))⟩

variable {P : Type} [Group P] {m : ℕ} {ν : Fin m → P}

abbrev Ab (P : Type) [Group P] := Additive (Group.Abelianization P)

def abMap (ν : Fin m → P) : Ab (FreeGroup (Fin m)) →+ Ab P :=
  (Group.Abelianization.map (FreeGroup.lift ν)).toAdditive

abbrev Hom (P : Type) [Group P] (M : Type) [AddCommGroup M] (n : ℕ) :=
  ↥(groupHomology (Rep.trivial ℤ P M) n)

/-- Relative integral homology through degree two of the pair
(BP, bouquet). The outer arrows in degree one are the marked map and
the identity in degree zero. -/
structure Integral (ν : Fin m → P) where
  r₀ : Type
  r₁ : Type
  r₂ : Type
  [add₀ : AddCommGroup r₀]
  [add₁ : AddCommGroup r₁]
  [add₂ : AddCommGroup r₂]
  les₀ : Window (AddMonoidHom.id ℤ) (AddMonoidHom.id (ZMod 1)) r₀
  les₁ : Window (abMap ν) (AddMonoidHom.id ℤ) r₁
  les₂ : Window (0 : ZMod 1 →+ Hom P ℤ 2) (abMap ν) r₂

attribute [instance] Integral.add₀ Integral.add₁ Integral.add₂

theorem Integral.vanish (s : Integral ν) (hb : AbelianBasis ν) (h₂ : H2Zero P) :
    Subsingleton s.r₀ ∧ Subsingleton s.r₁ ∧ Subsingleton s.r₂ := by
  have e : Function.Bijective (abMap ν) := hb
  exact ⟨s.les₀.vanish Function.surjective_id Function.injective_id,
    s.les₁.vanish e.2 Function.injective_id,
    s.les₂.vanish (fun y => ⟨0,h₂.elim _ _⟩) e.1⟩

/-- The coefficient h₁ is a quotient of ℤ/2. A coefficient quotient
which is not trivial has to be an isomorphism. -/
theorem zero_or_iso {A : Type} [AddCommGroup A] (f : ZMod 2 →+ A)
    (hf : Function.Surjective f) : Subsingleton A ∨ Function.Bijective f := by
  by_cases h : f 1 = 0
  · left
    have z (x : A) : x = 0 := by
      obtain ⟨y,rfl⟩ := hf x
      have e : y = 0 ∨ y = 1 := by revert y; decide
      rcases e with rfl | rfl
      · exact map_zero _
      · exact h
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  · right
    refine ⟨?_,hf⟩
    intro x y e
    have hxy : f (x-y) = 0 := by rw [map_sub,e,sub_self]
    have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases₂ (x-y) with h₀|h₁
    · exact sub_eq_zero.mp h₀
    · exact (h (h₁ ▸ hxy)).elim

/-- Standard data for the relative E² page. The universal-coefficient
implications only concern columns 0, 1, 2. In degrees 3 and 4 the bouquet
has no homology in the relevant two degrees. -/
structure Relative (ν : Fin m → P) (R : Type) [AddCommGroup R] where
  integral : Integral ν
  page : Fin 5 → Type
  [add : ∀ i, AddCommGroup (page i)]
  filtration : Filtration R page
  uct₀ : Subsingleton integral.r₀ → Subsingleton (page 0)
  uct₁ : Subsingleton integral.r₀ → Subsingleton integral.r₁ → Subsingleton (page 1)
  uct₂ : Subsingleton integral.r₁ → Subsingleton integral.r₂ → Subsingleton (page 2)
  h₁ : Type
  [coeff : AddCommGroup h₁]
  spin : ZMod 2 →+ h₁
  quotient : Function.Surjective spin
  zero_coeff : Subsingleton h₁ → Subsingleton (page 3)
  change_coeff : Function.Bijective spin → Nonempty (Factor (Hom P (ZMod 2) 3) (page 3))
  top : Factor (Hom P ℤ 4) (page 4)

attribute [instance] Relative.add Relative.coeff

theorem Relative.vanish {R : Type} [AddCommGroup R] (s : Relative ν R)
    (hb : AbelianBasis ν) (t : TargetGroup P) : Subsingleton R := by
  obtain ⟨h₀,h₁,h₂⟩ := s.integral.vanish hb t.h₂
  apply s.filtration.vanish
  intro i
  fin_cases i
  · exact s.uct₀ h₀
  · exact s.uct₁ h₀ h₁
  · exact s.uct₂ h₁ h₂
  · rcases zero_or_iso s.spin s.quotient with h|h
    · exact s.zero_coeff h
    · obtain ⟨f⟩ := s.change_coeff h
      exact f.vanish t.h₃
  · exact s.top.vanish t.h₄

end TwoLink.Ambient.Bordism
