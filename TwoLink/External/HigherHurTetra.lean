module

public import TwoLink.External.HigherHurTable

/-!
# Tetrahedral relations and commutativity

The four-row horn gives associativity up to the triangular relation.
Three applications of a five-row horn identify the operation on the
first three faces with that on the next three, and show commutativity.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur.Table

variable {S : Type} [Zero S] {n : ℕ}

private lemma four (T : Table S 3) (a b c d e f : S) (l : Fin 4) :
    let D := ![![a,b,c],![a,d,e],![b,d,f],![c,e,f]]
    (∀ i, i ≠ l → T.rel (D i)) → T.rel (D l) := by
  intro D h
  let M := ![![0,a,b,c],![a,0,d,e],![b,d,0,f],![c,e,f,0]]
  have hs : ∀ i j, M i j = M j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hr : ∀ i, row M i = D i := by
    intro i
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hr]
  exact T.horn M hs l fun i hi => (hr i).symm ▸ h i hi

def tri (T : Table S 3) : Tri S where
  R a b c := T.rel ![a,b,c]
  left a := by
    convert T.dup 1 (by decide) a using 1
    funext i
    fin_cases i <;> rfl
  right a := by
    convert T.dup 0 (by decide) a using 1
    funext i
    fin_cases i <;> rfl
  sum a c := by
    obtain ⟨b,h⟩ := T.fill 1 ![a,0,c]
    refine ⟨b,?_⟩
    convert h using 1
    funext i
    fin_cases i <;> rfl
  diff b c := by
    obtain ⟨a,h⟩ := T.fill 0 ![0,b,c]
    refine ⟨a,?_⟩
    convert h using 1
    funext i
    fin_cases i <;> rfl
  horn₁ {a b c d e f} h₀ h₂ h₃ := by
    apply T.four a b c d e f 1
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₂ | exact h₃ | exact (hi rfl).elim
  horn₂ {a b c d e f} h₀ h₁ h₃ := by
    apply T.four a b c d e f 2
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₃ | exact (hi rfl).elim
  horn₃ {a b c d e f} h₀ h₁ h₂ := by
    apply T.four a b c d e f 3
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact (hi rfl).elim

private lemma five (T : Table S 4) (a b c d e f g p q r : S) (l : Fin 5) :
    let D := ![![a,b,c,d],![a,e,f,g],![b,e,p,q],![c,f,p,r],![d,g,q,r]]
    (∀ i, i ≠ l → T.rel (D i)) → T.rel (D l) := by
  intro D h
  let M := ![![0,a,b,c,d],![a,0,e,f,g],![b,e,0,p,q],![c,f,p,0,r],![d,g,q,r,0]]
  have hs : ∀ i j, M i j = M j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hr : ∀ i, row M i = D i := by
    intro i
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hr]
  exact T.horn M hs l fun i hi => (hr i).symm ▸ h i hi

section FourFaces
variable (T : Table S 4) {a b c d x y u t : S}

theorem first_iff : T.init.tri.R a b c ↔ T.rel ![a,b,c,0] := by
  change T.rel (post ![a,b,c] 0) ↔ _
  rw [show post ![a,b,c] (0:S) = ![a,b,c,0] by funext i; fin_cases i <;> rfl]

theorem last_iff : T.tail.tri.R a b c ↔ T.rel ![0,a,b,c] := by
  change T.rel (pre 0 ![a,b,c]) ↔ _
  rw [show pre (0:S) ![a,b,c] = ![0,a,b,c] by funext i; fin_cases i <;> rfl]

private theorem slide (hr : T.init.tri.R a b y) :
    T.rel ![a,b,c,d] ↔ T.tail.tri.R y c d := by
  have h₀ := T.first_iff.mp (T.init.tri.right a)
  have h₁ := T.first_iff.mp hr
  have h₄ := T.last_iff.mp (T.tail.tri.left d)
  rw [T.last_iff]
  constructor
  · intro h₂
    apply T.five a a 0 0 b y 0 c d d 3
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₄ | exact (hi rfl).elim
  · intro h₃
    apply T.five a a 0 0 b y 0 c d d 2
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₃ | exact h₄ | exact (hi rfl).elim

private theorem rotate : T.rel ![a,0,t,d] ↔ T.init.tri.R a d t := by
  have h₀ := T.first_iff.mp (T.init.tri.left a)
  have h₁ := T.last_iff.mp (T.tail.tri.left d)
  have h₄ := T.first_iff.mp (T.init.tri.left d)
  rw [T.first_iff]
  constructor
  · intro h₂
    apply T.five 0 a a 0 0 d d t d 0 3
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₄ | exact (hi rfl).elim
  · intro h₃
    apply T.five 0 a a 0 0 d d t d 0 2
    intro i hi
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₃ | exact h₄ | exact (hi rfl).elim

theorem shift : T.tail.tri.R y t d ↔ T.init.tri.R y t d := by
  obtain ⟨a,ha⟩ := T.init.tri.diff 0 y
  rw [← T.slide ha,T.rotate]
  have hd := T.init.tri.left d
  exact ⟨fun h => T.init.tri.horn₃ ha h hd,fun h => T.init.tri.horn₁ ha hd h⟩

theorem symmetric : T.init.tri.Symmetric := by
  intro u t x h
  obtain ⟨d,hd⟩ := T.init.tri.diff 0 u
  have h₀ := T.last_iff.mp (T.tail.tri.left d)
  have h₁ := T.first_iff.mp (T.init.tri.left x)
  have h₃ := T.first_iff.mp (T.init.tri.horn₁ hd (T.init.tri.left x) h)
  have h₄ := T.first_iff.mp hd
  rw [← T.shift,T.last_iff]
  apply T.five 0 0 d d x x 0 t u 0 2
  intro i hi
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₃ | exact h₄ | exact (hi rfl).elim

end FourFaces

end TwoLink.External.HigherHur.Table
