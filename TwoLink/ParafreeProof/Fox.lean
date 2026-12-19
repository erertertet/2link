module

public import TwoLink.ParafreeProof.Frame
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The augmented Fox block

A row records the signed occurrences of y-edges in a word in (x,y).
We prove both the augmentation and the boundary formula. The only
test functions needed in the boundary formula are constant on x-edges.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

/-- Descent through an arbitrary surjection. -/
theorem descend_hom {S G A : Type} [Group S] [Group G] [Group A] {π : S →* G}
    (hπ : Function.Surjective π) (b : S →* A) (h : π.ker ≤ b.ker) :
    ∃ f : G →* A, ∀ s, f (π s) = b s := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  refine ⟨(QuotientGroup.lift _ b h).comp e.symm.toMonoidHom,fun s => ?_⟩
  have he : e.symm (π s) = QuotientGroup.mk' π.ker s :=
    e.symm_apply_eq.mpr rfl
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,he]
  rfl

namespace Fox

open Gradient

abbrev Row (p : ℕ) (G Y : Type) := (G × Y) →₀ ZMod p
abbrev Block (p : ℕ) (G Y : Type) := Y → Row p G Y

variable {G X Y : Type} [Group G] {p : ℕ}

def pair (r : Row p G Y) (a : G × Y → ZMod p) : ZMod p :=
  r.sum fun e c => c * a e

omit [Group G] in
lemma pair_add (r s : Row p G Y) (a : G × Y → ZMod p) :
    pair (r+s) a = pair r a + pair s a := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

omit [Group G] in
@[simp] lemma pair_zero (a : G × Y → ZMod p) : pair 0 a = 0 := by simp [pair]

omit [Group G] in
lemma pair_neg (r : Row p G Y) (a : G × Y → ZMod p) : pair (-r) a = -pair r a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← pair_add,neg_add_cancel,pair_zero]

omit [Group G] in
lemma pair_single (g : G) (y : Y) (a : G × Y → ZMod p) :
    pair (Finsupp.single (g,y) 1) a = a (g,y) := by simp [pair]

def moveRow (g : G) (r : Row p G Y) :=
  Finsupp.mapDomain (fun e => (g*e.1,e.2)) r

lemma pair_move (g : G) (r : Row p G Y) (a : G × Y → ZMod p) :
    pair (moveRow g r) a = pair r (fun e => a (g*e.1,e.2)) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

def eval (x : X → G) (y : Y → G) := FreeGroup.lift (Sum.elim x y)

def exponent (p : ℕ) (X Y : Type) :
    FreeGroup (X ⊕ Y) →* Multiplicative ((Y → ZMod p) → ZMod p) :=
  FreeGroup.lift (Sum.elim (fun _ => 1) (fun i => Multiplicative.ofAdd (fun b => b i)))

variable (x : X → G) (y : Y → G)

/-- The projection to the y-exponents maps the relators onto all the
coordinate vectors. This uses generation of G and the marked abelianization. -/
theorem augmented (hab : AbelianBasis x) (sur : Function.Surjective (eval x y))
    (p : ℕ) (i : Y) :
    ∃ w, eval x y w = 1 ∧ ∀ b : Y → ZMod p, (exponent p X Y w).toAdd b = b i := by
  let e := exponent p X Y
  let π := eval x y
  let K := π.ker.map e
  let q := QuotientGroup.mk' K
  have hk : π.ker ≤ (q.comp e).ker := fun s hs =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem _ hs)
  obtain ⟨f,hf⟩ := descend_hom (π := π) sur _ hk
  have h1 : f = 1 := by
    apply (hab.eval _).1
    funext j
    have h := hf (FreeGroup.of (Sum.inl j))
    simpa [π,eval,e,exponent] using h
  have he : e (FreeGroup.of (Sum.inr i)) ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact (hf _).symm.trans (DFunLike.congr_fun h1 _)
  obtain ⟨w,hw,ew⟩ := he
  refine ⟨w,hw,fun b => ?_⟩
  change (e w).toAdd b = _
  rw [ew]
  simp [e,exponent]

/-- A simultaneous Fox formula for all characters and all vertex potentials. -/
theorem row (p : ℕ) (w : FreeGroup (X ⊕ Y)) :
    ∃ r : Row p G Y,
      (∀ b, pair r (fun e => b e.2) = (exponent p X Y w).toAdd b) ∧
      ∀ f : G → ZMod p, (∀ j, x j ∈ periods f) → ∀ g : G,
        pair r (fun e => delta f (g*e.1) (y e.2)) = delta f g (eval x y w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    exact ⟨0,by simp,by simp [delta]⟩
  | of z =>
    cases z with
    | inl j =>
      refine ⟨0,by simp [exponent],fun f hf g => ?_⟩
      simp only [pair_zero,eval,FreeGroup.lift_apply_of,Sum.elim_inl]
      exact (delta_eq_zero.mpr (hf j g)).symm
    | inr i =>
      exact ⟨Finsupp.single (1,i) 1,by simp [pair_single,exponent],by simp [pair_single,eval]⟩
  | inv_of z ih =>
    obtain ⟨r,hr,hf⟩ := ih
    let l := (eval x y (FreeGroup.of z))⁻¹
    refine ⟨-moveRow l r,fun b => ?_,fun f h g => ?_⟩
    · rw [pair_neg,pair_move,hr,map_inv,toAdd_inv]
      rfl
    · rw [pair_neg,pair_move]
      simp only [← mul_assoc]
      rw [hf _ h]
      simp [l,delta]
  | mul v w ih ik =>
    obtain ⟨r,hr,hf⟩ := ih
    obtain ⟨s,hs,hg⟩ := ik
    refine ⟨r + moveRow (eval x y v) s,fun b => ?_,fun f h g => ?_⟩
    · rw [pair_add,pair_move,hr,hs,map_mul,toAdd_mul]
      rfl
    · rw [pair_add,pair_move,hf _ h]
      simp only [← mul_assoc]
      rw [hg _ h,map_mul]
      simp only [delta,mul_assoc]
      abel

/-- Augmentation written by testing against all column vectors. -/
def Augmented (U : Block p G Y) : Prop :=
  ∀ i (b : Y → ZMod p), pair (U i) (fun e => b e.2) = b i

def Cycles (U : Block p G Y) : Prop :=
  ∀ f : G → ZMod p, (∀ j, x j ∈ periods f) → ∀ g i,
    pair (U i) (fun e => delta f (g*e.1) (y e.2)) = 0

theorem square_block (hab : AbelianBasis x) (sur : Function.Surjective (eval x y))
    (p : ℕ) : ∃ U : Block p G Y, Augmented U ∧ Cycles x y U := by
  choose w hw he using augmented x y hab sur p
  choose r hr hf using fun i => row x y p (w i)
  refine ⟨r,fun i b => (hr i b).trans (he i b),fun f hh g i => ?_⟩
  rw [hf i f hh,hw]
  simp [delta]

end Fox
end TwoLink.Algebra
