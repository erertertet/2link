module

public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-!
# Groups free over a subgroup

The universal property of B ∗ F(Y) suffices throughout. We keep all
subgroups in the original ambient group, including after conjugation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {G K Y : Type} [Group G] [Group K]

def move (α : MulAut G) (B : Subgroup G) := B.comap α.symm.toMonoidHom

lemma mem_move (α : MulAut G) (B : Subgroup G) (x : G) :
    x ∈ move α B ↔ α.symm x ∈ B := Iff.rfl

lemma move_mem (α : MulAut G) {B : Subgroup G} {x : G} (h : x ∈ B) :
    α x ∈ move α B := (mem_move _ _ _).mpr (by rwa [α.symm_apply_apply])

def moveEquiv (α : MulAut G) (B : Subgroup G) : B ≃* move α B where
  toFun b := ⟨α b,move_mem α b.property⟩
  invFun b := ⟨α.symm b,b.property⟩
  left_inv b := Subtype.ext (α.symm_apply_apply b)
  right_inv b := Subtype.ext (α.apply_symm_apply b)
  map_mul' x y := Subtype.ext (map_mul α (x : G) (y : G))

@[simp] lemma move_one (B : Subgroup G) : move 1 B = B := by ext; rfl

lemma move_mul (α β : MulAut G) (B : Subgroup G) :
    move (α*β) B = move α (move β B) := rfl

lemma move_inf (α : MulAut G) (A B : Subgroup G) :
    move α (A ⊓ B) = move α A ⊓ move α B := rfl

lemma move_mono (α : MulAut G) {A B : Subgroup G} (h : A ≤ B) :
    move α A ≤ move α B := fun _ hx => h hx

abbrev conjSub (g : G) (B : Subgroup G) := move (MulAut.conj g) B

lemma mem_conjSub (g : G) (B : Subgroup G) (x : G) :
    x ∈ conjSub g B ↔ g⁻¹ * x * g ∈ B := Iff.rfl

lemma conjSub_mul (g h : G) (B : Subgroup G) :
    conjSub (g*h) B = conjSub g (conjSub h B) := by
  rw [conjSub, map_mul, move_mul]

@[simp] lemma conjSub_one (B : Subgroup G) : conjSub 1 B = B := by rw [conjSub, map_one, move_one]

lemma conjSub_self {B : Subgroup G} {g : G} (hg : g ∈ B) : conjSub g B = B := by
  ext x
  rw [mem_conjSub, B.mul_mem_cancel_right hg, B.mul_mem_cancel_left (B.inv_mem hg)]

lemma move_conjSub (α : MulAut G) (g : G) (B : Subgroup G) :
    move α (conjSub g B) = conjSub (α g) (move α B) := by
  ext x
  rw [mem_move, mem_conjSub, mem_conjSub, mem_move, map_mul, map_mul, map_inv,
    α.symm_apply_apply]

lemma free_of_equiv (e : G ≃* K) [IsFreeGroup G] : IsFreeGroup K :=
  ⟨⟨_, ⟨(IsFreeGroup.basis G).map e⟩⟩⟩

lemma free_of_injection [IsFreeGroup K] (f : G →* K) (hf : Function.Injective f) :
    IsFreeGroup G :=
  free_of_equiv (MulEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h => hf (congrArg Subtype.val h),
    f.rangeRestrict_surjective⟩).symm

lemma free_lift [IsFreeGroup G] {L : Type} [Group L]
    (q : K →* L) (hq : Function.Surjective q) (f : G →* L) :
    ∃ b : G →* K, q.comp b = f := by
  choose s hs using hq
  refine ⟨IsFreeGroup.lift (fun i => s (f (IsFreeGroup.of i))), IsFreeGroup.ext_hom ?_⟩
  intro i
  rw [MonoidHom.comp_apply, IsFreeGroup.lift_of, hs]

structure FreeOver (B : Subgroup G) (z : Y → G) : Prop where
  lift : ∀ (M : Type) [Group M] (b : B →* M) (u : Y → M),
    ∃ f : G →* M, (∀ x : B, f x = b x) ∧ ∀ y, f (z y) = u y
  ext : ∀ (M : Type) [Group M] (f g : G →* M), (∀ x : B, f x = g x) →
    (∀ y, f (z y) = g (z y)) → f = g

namespace FreeOver

variable {B : Subgroup G} {z : Y → G}

theorem moveBy (h : FreeOver B z) (α : MulAut G) : FreeOver (move α B) (α ∘ z) := by
  constructor
  · intro M _ b u
    obtain ⟨f,hf,hu⟩ := h.lift M (b.comp (moveEquiv α B).toMonoidHom) u
    refine ⟨f.comp α.symm.toMonoidHom, fun x => ?_, fun y => ?_⟩
    · have he := hf ((moveEquiv α B).symm x)
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at he
      exact he
    · simpa using hu y
  · intro M _ f g hb hu
    have he := h.ext M (f.comp α.toMonoidHom) (g.comp α.toMonoidHom)
      (fun b => hb (moveEquiv α B b)) hu
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := α.surjective x
    exact DFunLike.congr_fun he x

/-- Combining the basis of the core with the free letters. -/
theorem basis (h : FreeOver B z) {I : Type} (e : FreeGroup I ≃* B) :
    Function.Bijective (FreeGroup.lift (Sum.elim (fun i => (e (FreeGroup.of i) : G)) z)) := by
  let a : FreeGroup I →* FreeGroup (I ⊕ Y) := FreeGroup.lift (fun i => FreeGroup.of (.inl i))
  let b := a.comp e.symm.toMonoidHom
  obtain ⟨f,hf,hu⟩ := h.lift _ b (fun y => FreeGroup.of (.inr y))
  let l := FreeGroup.lift (Sum.elim (fun i => (e (FreeGroup.of i) : G)) z)
  have hl : f.comp l = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (i | y)
    · rw [MonoidHom.comp_apply]
      unfold l
      rw [FreeGroup.lift_apply_of, Sum.elim_inl, hf]
      change a (e.symm (e (FreeGroup.of i))) = _
      rw [e.symm_apply_apply]
      exact FreeGroup.lift_apply_of
    · simp [l, hu]
  have hr : l.comp f = MonoidHom.id _ := by
    apply h.ext
    · intro x
      have he : l.comp a = B.subtype.comp e.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro i
        simp [a,l]
      rw [MonoidHom.comp_apply, hf]
      change l (a (e.symm x)) = (x : G)
      exact (DFunLike.congr_fun he _).trans (congrArg B.subtype (e.apply_symm_apply x))
    · intro y
      simp [hu,l]
  exact ⟨Function.LeftInverse.injective (g := f) (fun x => DFunLike.congr_fun hl x),
    fun x => ⟨f x,DFunLike.congr_fun hr x⟩⟩

end FreeOver
end TwoLink.Algebra
