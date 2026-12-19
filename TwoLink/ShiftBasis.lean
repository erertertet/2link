module

public import TwoLink.CyclicSplit

/-!
# A finite presentation from a basis with two infinite families of translates

We isolate the feature of the cyclic cover in the proof of Lemma 4.1 and
Theorem 1.1 of Tursunbaev and Ignatev, arXiv:2612.22867v1, §§3-4 that is
used to obtain finite presentation. The finitely many middle basis elements
are indexed by C. For each j : A one tail starts at h+1 and goes up, while
the other starts at l-1 and goes down. No bound on the rank of the kernel
is assumed. The proof uses mutually inverse maps instead of an infinite
sequence of presentation transformations.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

/-- Basis indices for the kernel. -/
abbrev TailIndex (C A : Type) := C ⊕ (A × ℕ) ⊕ (A × ℕ)

/-- A cyclic cover with free kernel, a finite core when C is finite, and
translates of the remaining generators extending in both directions. -/
structure ShiftBasis (W C A : Type) [Group W] where
  χ : W →* Multiplicative ℤ
  t : W
  ht : χ t = Multiplicative.ofAdd 1
  basis : TailIndex C A → χ.ker
  free : Function.Bijective (FreeGroup.lift basis)
  edge : A → FreeGroup C
  up : ∀ j n, MulAut.conjNormal t (basis (.inr (.inl (j,n)))) =
    basis (.inr (.inl (j,n+1)))
  down : ∀ j n, MulAut.conjNormal t (basis (.inr (.inr (j,n+1)))) =
    basis (.inr (.inr (j,n)))
  enter : ∀ j, MulAut.conjNormal t (basis (.inr (.inr (j,0)))) =
    FreeGroup.lift (fun c => basis (.inl c)) (edge j)

namespace ShiftBasis

variable {W C A : Type} [Group W] (D : ShiftBasis W C A)

abbrev Letters (C A : Type) := C ⊕ Option A
abbrev Words (C A : Type) := FreeGroup (Letters C A)

def core (c : C) : D.χ.ker := D.basis (.inl c)
def upper (j : A) (n : ℕ) : D.χ.ker := D.basis (.inr (.inl (j,n)))
def lower (j : A) (n : ℕ) : D.χ.ker := D.basis (.inr (.inr (j,n)))

def survivor : Option A → W
  | none => D.t
  | some j => D.upper j 0

def generator : Letters C A → W :=
  Sum.elim (fun c => D.core c) D.survivor

def π : Words C A →* W := FreeGroup.lift D.generator

variable (C A) in
def stable : Words C A := FreeGroup.of (.inr none)

variable (C A) in
def coreWord : FreeGroup C →* Words C A :=
  FreeGroup.lift (fun c => FreeGroup.of (Sum.inl c))

variable (C) in
def upWord (j : A) : ℕ → Words C A
  | 0 => FreeGroup.of (.inr (some j))
  | n+1 => stable C A * upWord j n * (stable C A)⁻¹

def downWord (j : A) : ℕ → Words C A
  | 0 => (stable C A)⁻¹ * coreWord C A (D.edge j) * stable C A
  | n+1 => (stable C A)⁻¹ * downWord j n * stable C A

def spelling : TailIndex C A → Words C A
  | .inl c => FreeGroup.of (.inl c)
  | .inr (.inl (j,n)) => upWord C j n
  | .inr (.inr (j,n)) => D.downWord j n

/-- This is defined on the whole free kernel, with no choice of a normal word. -/
def spell : D.χ.ker →* Words C A :=
  (FreeGroup.lift D.spelling).comp (MulEquiv.ofBijective _ D.free).symm.toMonoidHom

theorem spell_basis (i : TailIndex C A) : D.spell (D.basis i) = D.spelling i := by
  let e := MulEquiv.ofBijective _ D.free
  have he : D.basis i = e (FreeGroup.of i) := FreeGroup.lift_apply_of.symm
  rw [he]
  change FreeGroup.lift D.spelling (e.symm (e _)) = _
  rw [e.symm_apply_apply, FreeGroup.lift_apply_of]

@[simp] theorem spell_core (c : C) : D.spell (D.core c) = FreeGroup.of (.inl c) :=
  D.spell_basis (.inl c)

@[simp] theorem spell_upper (j : A) (n : ℕ) : D.spell (D.upper j n) = upWord C j n :=
  D.spell_basis (.inr (.inl (j,n)))

@[simp] theorem spell_lower (j : A) (n : ℕ) : D.spell (D.lower j n) = D.downWord j n :=
  D.spell_basis (.inr (.inr (j,n)))

@[simp] theorem π_of (i : Letters C A) : D.π (FreeGroup.of i) = D.generator i :=
  FreeGroup.lift_apply_of

@[simp] theorem π_stable : D.π (stable C A) = D.t := D.π_of (.inr none)

theorem π_coreWord (r : FreeGroup C) :
    D.π (coreWord C A r) = (FreeGroup.lift D.core r : W) := by
  have he : D.π.comp (coreWord C A) = D.χ.ker.subtype.comp (FreeGroup.lift D.core) := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, coreWord, FreeGroup.lift_apply_of, π_of]
    rfl
  exact DFunLike.congr_fun he r

theorem π_upWord (j : A) (n : ℕ) :
    D.π (upWord C j n) = (D.upper j n : W) := by
  induction n with
  | zero => exact D.π_of (.inr (some j))
  | succ n ih =>
    rw [upWord, map_mul, map_mul, map_inv, π_stable, ih]
    exact congrArg D.χ.ker.subtype (D.up j n)

theorem π_downWord (j : A) (n : ℕ) :
    D.π (D.downWord j n) = (D.lower j n : W) := by
  induction n with
  | zero =>
    rw [downWord, map_mul, map_mul, map_inv, π_stable, π_coreWord]
    have he : D.t * (D.lower j 0 : W) * D.t⁻¹ = (FreeGroup.lift D.core (D.edge j) : W) :=
      congrArg D.χ.ker.subtype (D.enter j)
    rw [← he]
    group
  | succ n ih =>
    rw [downWord, map_mul, map_mul, map_inv, π_stable, ih]
    have he : D.t * (D.lower j (n+1) : W) * D.t⁻¹ = (D.lower j n : W) :=
      congrArg D.χ.ker.subtype (D.down j n)
    rw [← he]
    group

theorem on_basis {H : Type} [Group H] (f g : D.χ.ker →* H)
    (h : ∀ i, f (D.basis i) = g (D.basis i)) : f = g := by
  have h' : f.comp (FreeGroup.lift D.basis) = g.comp (FreeGroup.lift D.basis) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, h]
  apply MonoidHom.ext
  intro x
  obtain ⟨w,rfl⟩ := D.free.2 x
  exact DFunLike.congr_fun h' w

theorem π_spell (n : D.χ.ker) : D.π (D.spell n) = (n : W) := by
  have he : D.π.comp D.spell = D.χ.ker.subtype := by
    apply D.on_basis
    rintro (c | (⟨j,i⟩ | ⟨j,i⟩))
    · rw [MonoidHom.comp_apply, spell_basis]
      exact D.π_of (.inl c)
    · rw [MonoidHom.comp_apply, spell_basis]
      exact D.π_upWord j i
    · rw [MonoidHom.comp_apply, spell_basis]
      exact D.π_downWord j i
  exact DFunLike.congr_fun he n

theorem π_surjective : Function.Surjective D.π := by
  intro w
  obtain ⟨n,k,rfl⟩ := Cyclic.normalForm D.ht w
  exact ⟨D.spell n * (stable C A) ^ k, by rw [map_mul, π_spell, map_zpow, π_stable]⟩

/-- One relation per core basis element. -/
def rel (c : C) : Words C A :=
  stable C A * D.spell (D.core c) * (stable C A)⁻¹ /
    D.spell (MulAut.conjNormal D.t (D.core c))

theorem rel_kernel (c : C) : D.rel c ∈ D.π.ker := by
  rw [MonoidHom.mem_ker, rel, map_div, map_mul, map_mul, map_inv, π_stable,
    π_spell, π_spell, MulAut.conjNormal_apply]
  exact div_eq_one.mpr rfl

theorem spell_coreWord (r : FreeGroup C) :
    D.spell (FreeGroup.lift D.core r) = coreWord C A r := by
  have he : D.spell.comp (FreeGroup.lift D.core) = coreWord C A := by
    apply FreeGroup.ext_hom
    intro c
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, spell_core]
    exact FreeGroup.lift_apply_of.symm
  exact DFunLike.congr_fun he r

/-- All conjugation identities, including those at the joins, are consequences
of the core relations. -/
theorem compatible {H : Type} [Group H] (q : Words C A →* H)
    (hq : ∀ c, q (D.rel c) = 1) (n : D.χ.ker) :
    q (D.spell (MulAut.conjNormal D.t n)) =
      q (stable C A) * q (D.spell n) * (q (stable C A))⁻¹ := by
  let v := q.comp D.spell
  let α : MulAut D.χ.ker := MulAut.conjNormal D.t
  have he : v.comp α.toMonoidHom = (MulAut.conj (q (stable C A))).toMonoidHom.comp v := by
    apply D.on_basis
    intro i
    change q (D.spell (MulAut.conjNormal D.t (D.basis i))) =
      q (stable C A) * q (D.spell (D.basis i)) * (q (stable C A))⁻¹
    rcases i with c | (⟨j,l⟩ | ⟨j,_ | l⟩)
    · have e := hq c
      rw [rel, map_div, div_eq_one, map_mul, map_mul, map_inv] at e
      exact e.symm
    · rw [D.up, spell_basis, spell_basis]
      change q (upWord C j (l+1)) = q _ * q (upWord C j l) * _
      rw [upWord, map_mul, map_mul, map_inv]
    · rw [D.enter, spell_basis]
      change q (D.spell (FreeGroup.lift D.core (D.edge j))) =
        q _ * q (D.downWord j 0) * _
      rw [spell_coreWord, downWord, map_mul, map_mul, map_inv]
      group
    · rw [D.down, spell_basis, spell_basis]
      change q (D.downWord j l) = q _ * q (D.downWord j (l+1)) * _
      rw [downWord, map_mul, map_mul, map_inv]
      group
  exact DFunLike.congr_fun he n

theorem lift {H : Type} [Group H] (q : Words C A →* H)
    (hq : ∀ c, q (D.rel c) = 1) : ∃ f : W →* H, f.comp D.π = q := by
  obtain ⟨f,ht,hf⟩ := Cyclic.lift D.ht (q.comp D.spell) (q (stable C A))
    (D.compatible q hq)
  refine ⟨f, FreeGroup.ext_hom _ _ ?_⟩
  rintro (c | (_ | j))
  · rw [MonoidHom.comp_apply, π_of]
    change f (D.core c) = _
    rw [hf, MonoidHom.comp_apply, spell_core]
  · rw [MonoidHom.comp_apply, π_of]
    exact ht
  · rw [MonoidHom.comp_apply, π_of]
    change f (D.upper j 0) = _
    rw [hf, MonoidHom.comp_apply, spell_upper, upWord]

/-- Exact presentation, without any hypothesis on cardinalities. -/
theorem presentation : Subgroup.normalClosure (Set.range D.rel) = D.π.ker := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨c,rfl⟩
    exact D.rel_kernel c
  · let q := QuotientGroup.mk' (Subgroup.normalClosure (Set.range D.rel))
    obtain ⟨f,hf⟩ := D.lift q (fun c => (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨c,rfl⟩))
    intro w hw
    apply (QuotientGroup.eq_one_iff w).mp
    change q w = _
    rw [← hf, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]

include D in
theorem finitelyPresented [Finite C] [Finite A] : Group.IsFinitelyPresented W :=
  Group.IsFinitelyPresented.of_surjective D.π D.π_surjective
    ⟨Set.range D.rel, Set.finite_range _, D.presentation⟩

end ShiftBasis

end TwoLink.Algebra
