module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Integral middle-dimensional surgery, torsion step

A is H₂ before surgery, C is H₂ of the complement of the surgery sphere,
and B is H₂ after surgery. We use the two exact sequences and isotropy on
the new S² × S² boundary. No splitting of a torsion group is assumed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Surgery

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev Tor (A : Type) [AddCommGroup A] := ↥(Submodule.torsion ℤ A)

theorem torsion_iff (x : A) :
    x ∈ Submodule.torsion ℤ A ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n.val,mem_nonZeroDivisors_iff_ne_zero.mp n.property,hn⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,h⟩

theorem finite_torsion (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    Finite (Tor A) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion

def torMap (f : A →+ B) (x : Tor A) : Tor B :=
  ⟨f x.val, by
    obtain ⟨n,hn,he⟩ := (torsion_iff _).mp x.property
    exact (torsion_iff _).mpr ⟨n,hn,by rw [← map_zsmul,he,map_zero]⟩⟩

/-- Local surgery data. The square of the boundary class d v - a u
is ±2da. We only assume isotropy for classes that die in C. -/
structure Cut (x : A) (C B : Type) [AddCommGroup C] [AddCommGroup B] where
  p : C →+ A
  q : C →+ B
  u : C
  v : C
  parallel : p v = x
  old : Function.Surjective p
  new : Function.Surjective q
  oldKernel : ∀ z, p z = 0 ↔ ∃ a : ℤ, z = a • u
  newKernel : ∀ z, q z = 0 ↔ ∃ d : ℤ, z = d • v
  isotropic : ∀ d a : ℤ, d • v - a • u = 0 → 2*d*a = 0

namespace Cut

variable {x : A} (D : Cut x C B)

theorem kill_u : D.p D.u = 0 := (D.oldKernel _).mpr ⟨1,by simp⟩

theorem kill_v : D.q D.v = 0 := (D.newKernel _).mpr ⟨1,by simp⟩

theorem isotropic_cancel {d a : ℤ} (hd : d ≠ 0) (h : d • D.v = a • D.u) : a = 0 :=
  (mul_eq_zero.mp (D.isotropic d a (sub_eq_zero.mpr h))).resolve_left (mul_ne_zero (by decide) hd)

/-- Every nonzero integer annihilating x also annihilates its framed
parallel in the cut-open manifold. -/
theorem lift_order {d : ℤ} (hd : d ≠ 0) (hx : d • x = 0) : d • D.v = 0 := by
  obtain ⟨a,ha⟩ := (D.oldKernel _).mp (by rw [map_zsmul,D.parallel,hx] : D.p (d • D.v) = 0)
  rw [ha,D.isotropic_cancel hd ha,zero_smul]

/-- A second application of isotropy proves that the normal fiber has
infinite order, without any rational rank computation. -/
theorem fiber {d : ℤ} (hd : d ≠ 0) (hx : d • x = 0)
    {a : ℤ} (ha : a • D.u = 0) : a = 0 :=
  D.isotropic_cancel hd ((D.lift_order hd hx).trans ha.symm)

theorem tor_injective {d : ℤ} (hd : d ≠ 0) (hx : d • x = 0) :
    Function.Injective (torMap D.p) := by
  intro z w he
  have hp : D.p z.val = D.p w.val := congrArg Subtype.val he
  obtain ⟨a,ha⟩ := (D.oldKernel (z.val-w.val)).mp (by rw [map_sub,hp,sub_self])
  obtain ⟨n,hn,hz⟩ := (torsion_iff _).mp
    ((Submodule.torsion ℤ C).sub_mem z.property w.property)
  rw [ha, ← mul_smul] at hz
  have e := (mul_eq_zero.mp (D.fiber hd hx hz)).resolve_left hn
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [ha,e,zero_smul]

theorem tor_surjective {d : ℤ} (hd : d ≠ 0) (hx : d • x = 0) :
    Function.Surjective (torMap D.q) := by
  intro y
  obtain ⟨z,hz⟩ := D.new y.val
  obtain ⟨n,hn,hy⟩ := (torsion_iff _).mp y.property
  obtain ⟨a,ha⟩ := (D.newKernel (n • z)).mp (by rw [map_zsmul,hz,hy])
  refine ⟨⟨z,(torsion_iff _).mpr ⟨d*n,mul_ne_zero hd hn,?_⟩⟩,Subtype.ext hz⟩
  rw [mul_smul,ha,smul_comm,D.lift_order hd hx,smul_zero]

theorem tor_not_injective {d : ℤ} (hd : d ≠ 0) (hx : d • x = 0) (hne : x ≠ 0) :
    ¬ Function.Injective (torMap D.q) := by
  let v : Tor C := ⟨D.v,(torsion_iff _).mpr ⟨d,hd,D.lift_order hd hx⟩⟩
  intro hi
  have he : torMap D.q v = torMap D.q 0 :=
    Subtype.ext (D.kill_v.trans (map_zero D.q).symm)
  have hv : D.v = 0 := congrArg Subtype.val (hi he)
  exact hne (D.parallel.symm.trans (by rw [hv,map_zero]))

include D in
/-- Strict decrease of the size of the torsion subgroup. Only the old
group has to be finitely generated. Its free rank is allowed to grow. -/
theorem torsion_decreases [Module.Finite ℤ A] (hx : x ∈ Submodule.torsion ℤ A)
    (hne : x ≠ 0) : Nat.card (Tor B) < Nat.card (Tor A) := by
  obtain ⟨d,hd,hx⟩ := (torsion_iff x).mp hx
  let _ := finite_torsion A
  have hi := D.tor_injective hd hx
  have hs := D.tor_surjective hd hx
  let _ := Finite.of_injective _ hi
  let _ := Finite.of_surjective _ hs
  apply lt_of_lt_of_le _ (Nat.card_le_card_of_injective _ hi)
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hs) ?_
  intro he
  let _ := Fintype.ofFinite (Tor B)
  let _ := Fintype.ofFinite (Tor C)
  apply D.tor_not_injective hd hx hne
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,?_⟩).1
  simpa only [Nat.card_eq_fintype_card] using he.symm

end Cut
end TwoLink.Ambient.Surgery
