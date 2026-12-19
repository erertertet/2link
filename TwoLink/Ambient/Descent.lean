module

public import TwoLink.Ambient.FreeStep

/-!
# Integral surgery terminates

The induction keeps the two boundary markings. The alphabet of allowed
states and the operation of realizing one geometric cut are parameters.
In particular no bound on the new free rank is imposed in the torsion step.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Surgery

variable {H : Type} [AddCommGroup H]

/-- H stands for H₂(X). The two sections are the end inclusions, the map
back to H is the given marking, and K stands for H₃ of the cobordism.
The last two clauses are boundary duality over ℚ and integral duality
for functionals vanishing on the boundary, respectively. -/
structure Stage (H : Type) [AddCommGroup H] where
  A : Type
  [add : AddCommGroup A]
  [finite : Module.Finite ℤ A]
  K : Type
  [cycles : AddCommGroup K]
  f : A →+ H
  left : H →+ A
  right : H →+ A
  old : ∀ x, f (left x) = x
  new : ∀ x, f (right x) = x
  form : H →+ H →+ ℤ
  meet : K →+ A →+ ℤ
  annihilator : ∀ x y, (∀ a b, left a + right b = 0 → form x a - form y b = 0) →
    ∃ n : ℤ, n ≠ 0 ∧ n • (left x + right y) = 0
  dual : ∀ l : A →+ ℤ, (∀ a, l (left a) = 0) → (∀ b, l (right b) = 0) →
    ∃ z : K, meet z = l

attribute [instance] Stage.add Stage.finite Stage.cycles

namespace Stage

variable (V : Stage H)

/-- The integral markings agree once torsion is gone. -/
theorem ends [Module.IsTorsionFree ℤ V.A] (a : H) : V.left a = V.right a := by
  have he (x y : H) (h : V.left x + V.right y = 0) : x+y = 0 := by
    have e := congrArg V.f h
    rwa [map_add,V.old,V.new,map_zero] at e
  obtain ⟨n,hn,h⟩ := V.annihilator a (-a) (by
    intro x y hxy
    rw [map_neg,AddMonoidHom.neg_apply,sub_neg_eq_add,← map_add,he _ _ hxy,map_zero])
  rw [map_neg, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hn)

/-- Surjectivity is automatic. Once the kernel is trivial the induced
isomorphism between the two marked ends is literally the identity. -/
theorem terminal (h : Function.Injective V.f) :
    Function.Bijective V.left ∧ Function.Bijective V.right ∧ V.left = V.right := by
  have e : V.left = V.right := AddMonoidHom.ext fun x => h ((V.old x).trans (V.new x).symm)
  have hb : Function.Bijective V.left := by
    refine ⟨Function.LeftInverse.injective V.old,fun y => ⟨V.f y,h (V.old _)⟩⟩
  exact ⟨hb,e ▸ hb,e⟩

/-- Torsion in the cobordism maps to zero in the free ambient group. -/
theorem kills_torsion [Module.IsTorsionFree ℤ H] {x : V.A}
    (hx : x ∈ Submodule.torsion ℤ V.A) : V.f x = 0 := by
  obtain ⟨n,hn,he⟩ := (torsion_iff x).mp hx
  exact (smul_eq_zero.mp (show n • V.f x = 0 by rw [← map_zsmul,he,map_zero])).resolve_left hn

def complexity : ℕ × ℕ := (Nat.card (Tor V.A),Module.finrank ℤ V.A)

theorem trivial_tor [Module.IsTorsionFree ℤ V.A] : Nat.card (Tor V.A) = 1 := by
  rw [Tor,Submodule.isTorsionFree_iff_torsion_eq_bot.mp (by infer_instance)]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- The relation on homology associated to a single framed sphere surgery.
The last equation expresses the composite of the first two arrows in the
relative exact sequence H₃(V) → ℤ → H₂(C). -/
def Operates (W : Stage H) (x : V.A) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (D : Cut x C W.A), ∀ z, V.meet z x • D.u = 0

abbrev Smaller (W : Stage H) : Prop :=
  Prod.Lex (· < ·) (· < ·) V.complexity W.complexity

theorem torsion_step {W : Stage H} {x : V.A} (hx : x ∈ Submodule.torsion ℤ V.A)
    (hne : x ≠ 0) (op : V.Operates W x) : W.Smaller V := by
  obtain ⟨C,_,D,_⟩ := op
  exact Prod.Lex.left _ _ (D.torsion_decreases hx hne)

theorem free_step [Module.IsTorsionFree ℤ V.A] {W : Stage H} {x : V.A}
    (l : V.A →+ ℤ) (hl : l x = 1) (ho : ∀ y, l (V.left y) = 0)
    (op : V.Operates W x) : W.Smaller V := by
  obtain ⟨C,_,D,les⟩ := op
  obtain ⟨z,hz⟩ := V.dual l ho (fun y => by rw [← V.ends,ho])
  have hu := les z
  rw [hz,hl,one_smul] at hu
  obtain ⟨ht,hr⟩ := D.free_decreases hu l hl
  unfold Smaller complexity
  rw [V.trivial_tor,W.trivial_tor]
  exact Prod.Lex.right _ (by omega)

end Stage

variable {W : Type*} (data : W → Stage H) (move : W → W → Prop)

/-- Geometric realization is needed only one sphere at a time. -/
def SingleSurgery : Prop :=
  ∀ (v : W) (x : (data v).A), (data v).f x = 0 → x ≠ 0 →
    ∃ w, move v w ∧ (data v).Operates (data w) x

theorem reduce [Module.IsTorsionFree ℤ H] (s : SingleSurgery data move) (v : W)
    (hf : ¬ Function.Injective (data v).f) : ∃ w, move v w ∧ (data w).Smaller (data v) := by
  by_cases h : Submodule.torsion ℤ (data v).A = ⊥
  · have : Module.IsTorsionFree ℤ (data v).A :=
      Submodule.isTorsionFree_iff_torsion_eq_bot.mpr h
    obtain ⟨x,hx,l,hl,ho⟩ := primitive _ _ (data v).old hf
    have hne : x ≠ 0 := by intro h; rw [h,map_zero] at hl; exact zero_ne_one hl
    obtain ⟨w,hw,op⟩ := s v x hx hne
    exact ⟨w,hw,(data v).free_step l hl ho op⟩
  · obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨w,hw,op⟩ := s v x ((data v).kills_torsion hx) hne
    exact ⟨w,hw,(data v).torsion_step hx hne op⟩

/-- Termination with marked integral H₂-isomorphisms, along an actual
finite chain of allowed moves. -/
theorem finish [Module.IsTorsionFree ℤ H] (s : SingleSurgery data move) (v : W) :
    ∃ w, Relation.ReflTransGen move v w ∧ Function.Bijective (data w).left ∧
      Function.Bijective (data w).right ∧ (data w).left = (data w).right := by
  let order := invImage (fun w => (data w).complexity) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)
  induction v using order.wf.induction with
  | h v ih =>
    by_cases hf : Function.Injective (data v).f
    · exact ⟨v,.refl,(data v).terminal hf⟩
    · obtain ⟨w,hw,lt⟩ := reduce data move s v hf
      obtain ⟨u,hu,h⟩ := ih w lt
      exact ⟨u,hu.head hw,h⟩

end TwoLink.Ambient.Surgery
