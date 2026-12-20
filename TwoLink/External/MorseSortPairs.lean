module

public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Card
public import TwoLink.External.MorseRimHeight
import Mathlib.Tactic.Linarith

/-!
# Adjacent inversions in a finite set of distinct real values

The priority may have ties. If any pair occurs out of order, one
such pair has no intervening value, and can be isolated in a
closed interval. Moving either member past its neighbor removes
the inversion without introducing any others.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Sort

open Set Function

variable {X : Type} {S : Set X} {f g : X → ℝ} {ρ : X → ℕ} {x y : X}

def inversions (S : Set X) (f : X → ℝ) (ρ : X → ℕ) : Set (X × X) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ f p.1 < f p.2 ∧ ρ p.2 < ρ p.1}

lemma finite (hs : S.Finite) : (inversions S f ρ).Finite :=
  (hs.prod hs).subset fun _ h => ⟨h.1,h.2.1⟩

def Adjacent (S : Set X) (f : X → ℝ) (x y : X) : Prop :=
  x ∈ S ∧ y ∈ S ∧ f x < f y ∧ ∀ z ∈ S, f x < f z → f z < f y → False

theorem inversion (hs : S.Finite) (hne : (inversions S f ρ).Nonempty) :
    ∃ x y, Adjacent S f x y ∧ ρ y < ρ x := by
  obtain ⟨⟨x,y⟩,⟨hx,hy,he,hi⟩,h⟩ := Set.exists_min_image _ (fun p : X × X => f p.2 - f p.1)
    (finite hs) hne
  refine ⟨x,y,⟨hx,hy,he,?_⟩,hi⟩
  intro z hz hl hr
  rcases lt_or_ge (ρ z) (ρ x) with hρ | hρ
  · have hh : f y - f x ≤ f z - f x := h (x,z) ⟨hx,hz,hl,hρ⟩
    linarith
  have hh : f y - f x ≤ f y - f z := h (z,y) ⟨hz,hy,hr,hi.trans_le hρ⟩
  linarith

lemma uniform_gap (hs : S.Finite) {a b : ℝ} (h : ∀ z ∈ S, f z < a ∨ b < f z) :
    ∃ p : ℝ, 0 < p ∧ ∀ z ∈ S, f z < a-p ∨ b+p < f z := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert z S _ _ ih =>
    obtain ⟨p,hp,hh⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    have hz := h z (mem_insert _ _)
    let d := max (a-f z) (f z-b)
    have hd : 0 < d := hz.elim (fun h => lt_max_of_lt_left (by linarith))
      (fun h => lt_max_of_lt_right (by linarith))
    let q := min p (d/2)
    have h₁ : q ≤ p := min_le_left _ _
    have h₂ : q < d := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨q,lt_min hp (half_pos hd),?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact (lt_max_iff.mp h₂).imp (fun h => by linarith) (fun h => by linarith)
    exact (hh _ hx).imp (fun h => by linarith) (fun h => by linarith)

def Isolated (S : Set X) (f : X → ℝ) (x y : X) (p : ℝ) : Prop :=
  ∀ z ∈ S, f z ∈ Icc (f x-p) (f y+p) → z = x ∨ z = y

lemma Adjacent.buffer (h : Adjacent S f x y) (hs : S.Finite) (hi : InjOn f S)
    (ha : 0 < f x) (hb : f y < 1) :
    ∃ p, 0 < p ∧ 0 < f x-p ∧ f y+p < 1 ∧ Isolated S f x y p := by
  have hh (z : X) (hz : z ∈ S \ {x,y}) : f z < f x ∨ f y < f z := by
    by_contra! hn
    have hl := hn.1.lt_of_ne fun he => hz.2 (Or.inl (hi h.1 hz.1 he).symm)
    have hr := hn.2.lt_of_ne fun he => hz.2 (Or.inr (hi hz.1 h.2.1 he))
    exact h.2.2.2 _ hz.1 hl hr
  obtain ⟨q,hq,hg⟩ := uniform_gap hs.sdiff hh
  let p := min q (min (f x/2) ((1-f y)/2))
  have h₁ : p ≤ q := min_le_left _ _
  have h₂ : p ≤ f x/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : p ≤ (1-f y)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨p,lt_min hq (lt_min (half_pos ha) (half_pos (sub_pos.mpr hb))),by linarith,
    by linarith,?_⟩
  intro z hz he
  by_contra hn
  rcases hg z ⟨hz,hn⟩ with h | h <;> linarith [he.1,he.2]

lemma decrease (hs : S.Finite) (ha : Adjacent S f x y) (hi : ρ y < ρ x)
    {p : ℝ} (hp₀ : 0 < p) (hp : Isolated S f x y p)
    (hxy : g y < g x) (hl : f x-p < g y) (hr : g x < f y+p)
    (he : ∀ z ∈ S, z ≠ x → z ≠ y → g z = f z) :
    (inversions S g ρ).ncard < (inversions S f ρ).ncard := by
  have ho (z : X) (hz : z ∈ S) (hx : z ≠ x) (hy : z ≠ y) :
      f z < f x-p ∨ f y+p < f z := by
    by_contra! h
    exact (hp _ hz h).elim hx hy
  refine ncard_lt_ncard ⟨?_,fun h => h (a := (x,y)) ⟨ha.1,ha.2.1,ha.2.2.1,hi⟩ |>.2.2.1.not_ge
    hxy.le⟩ (finite hs)
  rintro ⟨z,w⟩ ⟨hz,hw,hwz,hρ⟩
  change g z < g w at hwz
  change ρ w < ρ z at hρ
  refine ⟨hz,hw,?_,hρ⟩
  change f z < f w
  by_cases hz' : z = x
  · subst z
    have h₁ : w ≠ x := fun h => hwz.ne (congrArg g h.symm)
    have h₂ : w ≠ y := fun h => hwz.not_ge (by rw [h];exact hxy.le)
    rw [he _ hw h₁ h₂] at hwz
    rcases ho _ hw h₁ h₂ with h|h <;> linarith [ha.2.2.1]
  by_cases hz'' : z = y
  · subst z
    have h₁ : w ≠ x := fun h => hρ.not_ge (by rw [h];exact hi.le)
    have h₂ : w ≠ y := fun h => hwz.ne (congrArg g h.symm)
    rw [he _ hw h₁ h₂] at hwz
    rcases ho _ hw h₁ h₂ with h|h <;> linarith [ha.2.2.1]
  rw [he _ hz hz' hz''] at hwz
  by_cases hw' : w = x
  · subst w
    rcases ho _ hz hz' hz'' with h|h <;> linarith [ha.2.2.1]
  by_cases hw'' : w = y
  · subst w
    rcases ho _ hz hz' hz'' with h|h <;> linarith [ha.2.2.1]
  rwa [he _ hw hw' hw''] at hwz

end TwoLink.External.Morse.Sort
