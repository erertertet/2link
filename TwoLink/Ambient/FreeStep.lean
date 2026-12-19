module

public import TwoLink.Ambient.Torsion

/-!
# Primitive surgery and the free rank

A splitting gives an integral dual to a primitive kernel class that vanishes
on the incoming end. A unit intersection kills the normal fiber. The two
exact sequences then give the actual splitting H₂(old) ≃ H₂(new) × ℤ.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Surgery

variable {A B C H : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup H]

theorem primitive [Module.Finite ℤ A] [Module.IsTorsionFree ℤ A]
    (f : A →+ H) (s : H →+ A) (hs : ∀ y, f (s y) = y) (hf : ¬ Function.Injective f) :
    ∃ x : A, f x = 0 ∧ ∃ l : A →+ ℤ, l x = 1 ∧ ∀ y, l (s y) = 0 := by
  let K := LinearMap.ker f.toIntLinearMap
  have hK : K ≠ ⊥ := by
    intro he
    exact hf (LinearMap.ker_eq_bot.mp he)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have : Nontrivial K := ⟨⟨⟨x,hx⟩,0,fun he => hne (congrArg Subtype.val he)⟩⟩
  let b := Module.Free.chooseBasis ℤ K
  obtain ⟨i⟩ := (inferInstance : Nonempty (Module.Free.ChooseBasisIndex ℤ K))
  let p : A →+ K := {
    toFun := fun z => ⟨z-s (f z),show f (z-s (f z)) = 0 by rw [map_sub,hs,sub_self]⟩
    map_zero' := Subtype.ext (by change (0 : A) - s (f 0) = 0; simp)
    map_add' := fun z w => Subtype.ext (by
      change z + w - s (f (z+w)) = z - s (f z) + (w - s (f w))
      rw [map_add,map_add]
      abel)
  }
  have hp (z : K) : p z.val = z := by
    apply Subtype.ext
    change z.val - s (f z.val) = z.val
    rw [show f z.val = 0 from z.property,map_zero,sub_zero]
  have hps (y : H) : p (s y) = 0 := by
    apply Subtype.ext
    change s y - s (f (s y)) = 0
    rw [hs,sub_self]
  refine ⟨(b i).val,(b i).property,(b.coord i).toAddMonoidHom.comp p,?_,?_⟩
  · change b.coord i (p (b i).val) = 1
    classical
    rw [hp,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  · intro y
    rw [AddMonoidHom.comp_apply,hps,map_zero]

namespace Cut

variable {x : A} (D : Cut x C B)

theorem old_bijective (h : D.u = 0) : Function.Bijective D.p := by
  refine ⟨?_,D.old⟩
  intro z w he
  obtain ⟨a,ha⟩ := (D.oldKernel (z-w)).mp (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp (ha.trans (by rw [h,smul_zero]))

/-- Record the killed coordinate along with the new class. -/
theorem new_bijective (l : A →+ ℤ) (hl : l x = 1) :
    Function.Bijective (D.q.prod (l.comp D.p)) := by
  constructor
  · intro z w he
    have hq : D.q z = D.q w := congrArg Prod.fst he
    have hp : l (D.p z) = l (D.p w) := congrArg Prod.snd he
    obtain ⟨a,ha⟩ := (D.newKernel (z-w)).mp (by rw [map_sub,hq,sub_self])
    have e : l (D.p (z-w)) = 0 := by rw [map_sub,map_sub,hp,sub_self]
    rw [ha,map_zsmul,D.parallel,map_zsmul,hl,smul_eq_mul,mul_one] at e
    exact sub_eq_zero.mp (ha.trans (by rw [e,zero_smul]))
  · rintro ⟨y,n⟩
    obtain ⟨z,hz⟩ := D.new y
    refine ⟨z + (n - l (D.p z)) • D.v,Prod.ext ?_ ?_⟩
    · change D.q _ = y
      rw [map_add,hz,map_zsmul,D.kill_v,smul_zero,add_zero]
    · change l (D.p _) = n
      rw [map_add,map_zsmul,D.parallel,map_add,map_zsmul,hl,smul_eq_mul,mul_one]
      abel

def split (hu : D.u = 0) (l : A →+ ℤ) (hl : l x = 1) : B × ℤ ≃+ A :=
  (AddEquiv.ofBijective _ (D.new_bijective l hl)).symm.trans
    (AddEquiv.ofBijective _ (D.old_bijective hu))

theorem free_decreases [Module.Finite ℤ A] [Module.Finite ℤ B]
    [Module.IsTorsionFree ℤ A] (hu : D.u = 0) (l : A →+ ℤ) (hl : l x = 1) :
    Module.IsTorsionFree ℤ B ∧ Module.finrank ℤ B + 1 = Module.finrank ℤ A := by
  let e := D.split hu l hl
  have ht : Module.IsTorsionFree ℤ B := by
    apply Function.Injective.moduleIsTorsionFree (fun b : B => e (b,0))
    · exact fun _ _ he => congrArg Prod.fst (e.injective he)
    · intro r b
      rw [← map_zsmul, Prod.smul_mk, smul_zero]
  refine ⟨ht,?_⟩
  have h := (e.toIntLinearEquiv (modM := AddCommGroup.toIntModule _) (modM₂ :=
    AddCommGroup.toIntModule _)).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact h

end Cut
end TwoLink.Ambient.Surgery
