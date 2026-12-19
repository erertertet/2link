module

public import TwoLink.ParafreeProof.Frame
public import TwoLink.FreeCore
public import TwoLink.ShiftBasis

/-!
# The two tails in the cyclic kernel

The displacement bound d gives the middle intervals I = [-d,d] and
J = [-2d,2d]. The cuts from the finite alphabet argument are then
combined with the purely group-theoretic free-core theorem.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Frame

open Gradient

variable {W X Y : Type} [Group W] {p : ℕ} (d : ℕ)

abbrev Ends (X : Type) := (X × ℕ) ⊕ (X × ℕ)

def label : Ends X → X
  | .inl v => v.1
  | .inr v => v.1

def place : Ends X → ℤ
  | .inl v => (d:ℤ)+d+1+v.2
  | .inr v => -((d:ℤ)+d+1+v.2)

lemma outside (i : Ends X) : (d:ℤ)+d < place d i ∨ place d i < -((d:ℤ)+d) := by
  cases i <;> simp only [place] <;> omega

lemma place_unique {i j : Ends X} (h : place d i = place d j) (e : label i = label j) : i = j := by
  rcases i with ⟨u,n⟩|⟨u,n⟩ <;> rcases j with ⟨v,m⟩|⟨v,m⟩ <;>
    simp only [place,label] at h e <;> subst v <;> first | omega | (rw [show n = m by omega])

variable (D : Frame W X Y)

def tail (i : Ends X) := D.slide (place d i) (D.x (label i))

def band (r : ℕ) (a : X → D.χ.ker) : Set D.χ.ker :=
  Set.range (fun v : Set.Icc (-(r:ℤ)) (r:ℤ) × X => D.slide v.1 (a v.2))

lemma in_band {n : ℤ} {r : ℕ} (h₁ : -(r:ℤ) ≤ n) (h₂ : n ≤ r)
    (a : X → D.χ.ker) (j : X) : D.slide n (a j) ∈ D.band r a := ⟨(⟨n,h₁,h₂⟩,j),rfl⟩

def middle : Subgroup D.χ.ker :=
  Subgroup.closure (D.band (d+d) D.x ∪
    Set.range (fun v : Set.Icc (-(d:ℤ)) (d:ℤ) × Y => D.slide v.1 (D.y v.2)))

lemma middle_fg [Finite X] [Finite Y] : Group.FG (D.middle d) :=
  (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr
    ⟨_, rfl, (Set.finite_range _).union (Set.finite_range _)⟩)

lemma x_mid {n : ℤ} (h₁ : -((d:ℤ)+d) ≤ n) (h₂ : n ≤ (d:ℤ)+d) (j : X) :
    D.slide n (D.x j) ∈ D.middle d :=
  Subgroup.subset_closure (Or.inl (D.in_band (by omega) (by omega) D.x j))

lemma y_mid {n : ℤ} (h₁ : -(d:ℤ) ≤ n) (h₂ : n ≤ d) (i : Y) :
    D.slide n (D.y i) ∈ D.middle d :=
  Subgroup.subset_closure (Or.inr ⟨(⟨n,h₁,h₂⟩,i),rfl⟩)

variable {D d} [Fact p.Prime]

theorem Controlled.generate (h : D.Controlled p d) :
    Cut.Generates (D.middle d) (D.tail d) := by
  intro H hB hT
  apply h.generates H
  · intro n j
    by_cases hi : (d:ℤ)+d < n
    · have hx := hT (.inl (j,(n-d-d-1).toNat))
      simp only [tail,place,label] at hx
      rwa [show (d:ℤ)+d+1+↑(n-d-d-1).toNat = n by omega] at hx
    by_cases lo : n < -((d:ℤ)+d)
    · have hx := hT (.inr (j,(-n-d-d-1).toNat))
      simp only [tail,place,label] at hx
      rwa [show -((d:ℤ)+d+1+↑(-n-d-d-1).toNat) = n by omega] at hx
    exact hB (D.x_mid d (by omega) (by omega) j)
  · exact fun n hl hr i => hB (D.y_mid d hl hr i)

theorem Controlled.edge [Finite Y] (h : D.Controlled p d) (i : Ends X) :
    Isolate p D.χ D.first D.extra d (D.t^(place d i)) (some (label i)) := by
  rcases outside d i with hi|lo
  · exact h.back.isolate h.comparison h.residual D.ht₁ (by rw [ht_zpow D.ht₁]; omega) _
  · have hv : D.χ⁻¹ D.t⁻¹ = .ofAdd 1 := by
      rw [MonoidHom.inv_apply,map_inv,inv_inv,D.ht₁]
    exact Isolate.flip (h.front.isolate h.comparison h.residual hv
      (by rw [ht_flip,ht_zpow D.ht₁]; omega) _)

lemma position {g : D.χ.ker} {n m : ℤ} :
    (g : W)*D.t^n = D.t^m ↔ g = 1 ∧ n = m := by
  constructor
  · intro h
    exact Cyclic.normalForm_unique D.ht₁ (h.trans (one_mul _).symm)
  · rintro ⟨rfl,rfl⟩
    exact one_mul _

theorem Controlled.cuts [Finite Y] (h : D.Controlled p d) :
    Cut.Cuts (D.middle d) (D.tail d) := by
  classical
  intro i
  obtain ⟨f,hx,hy⟩ := h.edge i
  have et : D.t ∈ periods f := by
    intro g
    apply delta_eq_zero.mp
    simpa [first,spike] using hx g none
  let F (g : D.χ.ker) := f g
  have dx (g : D.χ.ker) (n : ℤ) (j : X) :
      delta F g (D.slide n (D.x j)) =
        if (g = 1 ∧ n = place d i) ∧ j = label i then 1 else 0 := by
    change delta f g (D.slide n (D.x j)) = _
    rw [D.delta_slide f et,← show D.first (some j) = (D.x j : W) from rfl,hx]
    simp only [spike,position,Option.some.injEq]
  have hb : D.middle d ≤ periods F := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨⟨n,j⟩,rfl⟩ | ⟨⟨n,j⟩,rfl⟩) g
    · have ne : n.val ≠ place d i := by
        obtain ⟨hl,hr⟩ := n.property
        have := outside d i
        omega
      apply delta_eq_zero.mp
      rw [dx]
      simp [ne]
    · apply delta_eq_zero.mp
      change delta f g (D.slide n (D.y j)) = _
      rw [D.delta_slide f et]
      have he : ht D.χ ((g : W)*D.t^(n:ℤ)) = n :=
        congrArg Multiplicative.toAdd (Cyclic.height_normal D.ht₁ g _)
      exact hy _ (by rw [he]; exact n.property.1) (by rw [he]; exact n.property.2) j
  let P (g : D.χ.ker) := F g ≠ F 1
  refine ⟨P,fun he => he rfl,?_,fun g v => by unfold P; rw [show F _ = F g from hb v.property g],?_⟩
  · have he := dx 1 (place d i) (label i)
    simp only [delta,one_mul,ite_true,and_self] at he
    intro eq
    change F (D.slide (place d i) (D.x (label i))) = F 1 at eq
    rw [eq,sub_self] at he
    exact zero_ne_one he
  · intro g j ne
    have dne : delta F g (D.tail d j) ≠ 0 := by
      intro e
      exact ne (by unfold P; rw [delta_eq_zero.mp e])
    rw [tail,dx] at dne
    split at dne
    · next he => exact ⟨he.1.1,place_unique d he.1.2 he.2⟩
    · contradiction

/-- Lemma 4.1, with the free product expressed by its universal property. -/
theorem Controlled.split [Finite Y] (h : D.Controlled p d) :
    FreeOver (D.middle d) (D.tail d) :=
  Cut.freeOver h.generate h.cuts

theorem Controlled.core [Finite X] [Finite Y] (h : D.Controlled p d) :
    Core (D.middle d) :=
  ⟨D.middle_fg _,_,_,h.split⟩

theorem Controlled.middle_free [Finite X] [Finite Y] (h : D.Controlled p d) :
    IsFreeGroup (D.middle d) :=
  finite_free_core h.comparison h.residual D.ht₁ h.core

end TwoLink.Algebra.Frame
