module

public import TwoLink.External.SurgeryReplacement
public import TwoLink.External.MeridianState

/-!
# The meridian map across surgery tangent to a regular fibre

In the old tube the fibre is the kernel of a linear map in the
normal coordinates. The replacement carries the intersection of
this kernel with the belt sphere, times the entire new disk. The
radius used on the new patch is smooth and strictly positive.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Function SurgerySpace MeridianAttach
open scoped ContDiff

namespace MeridianAttach

variable {m : ℕ} {B : Type} [TopologicalSpace B] (a : Fin m → C(Sphere 1,B))

lemma disk_center (i j : Fin m) (v : E 2) :
    disk a i v = center a j ↔ j = i ∧ v = 0 := by
  constructor
  · intro h
    have k := disk_unique a (by simp : ‖(0:E 2)‖ < 1) h.symm
    exact ⟨k.1,k.2.symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

end MeridianAttach

namespace Meridian.Trace.State

open Real

variable {m p q n : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State}

/-- A strictly positive smooth substitute for the norm, unchanged
outside the unit ball. -/
def beltRadius (v : E n) : ℝ := √(‖v‖^2 + (1 - smoothTransition (‖v‖^2)))

lemma belt_pos_sq (v : E n) : 0 < ‖v‖^2 + (1 - smoothTransition (‖v‖^2)) := by
  by_cases hv : v = 0
  · subst v
    simp
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hv))
    (sub_nonneg.mpr (smoothTransition.le_one _))

lemma belt_pos (v : E n) : 0 < beltRadius v := Real.sqrt_pos.2 (belt_pos_sq v)

lemma belt_smooth (n : ℕ) : ContDiff ℝ ∞ (@beltRadius n) := by
  have h : ContDiff ℝ ∞ (fun v : E n => ‖v‖^2) := contDiff_norm_sq ℝ
  exact (h.add (contDiff_const.sub (smoothTransition.contDiff.comp h))).sqrt
    fun v => (belt_pos_sq v).ne'

lemma belt_eq {v : E n} (hv : 1 ≤ ‖v‖) : beltRadius v = ‖v‖ := by
  rw [beltRadius,smoothTransition.one_of_one_le (by nlinarith : 1 ≤ ‖v‖^2),
    sub_self,add_zero,Real.sqrt_sq (norm_nonneg _)]

structure Tangent (S : M.State) (i : Fin m) (D : Site S.V p q) where
  b : E (q+1) →L[ℝ] E 2
  φ : C(E (q+1),E 2)
  zero : ∀ v, φ v = 0 ↔ b v = 0
  value : ∀ z : Patch p q, S.f (D.t.map z) = disk M.a i (φ z.2)

namespace Tangent

variable {i : Fin m} {D : Site S.V p q} (A : S.Tangent i D)

attribute [local instance] Ambient.Cobordism.hausdorff Ambient.Cobordism.countable
  Ambient.Cobordism.smooth

def patch : C(Patch q p,Y M.a) where
  toFun z := disk M.a i (A.φ (beltRadius z.2 • z.1.val))
  continuous_toFun := by
    have := (belt_smooth (p+1)).continuous
    fun_prop

lemma patch_flip (z : Patch p q) (hz : 1 ≤ ‖z.2‖) :
    A.patch (flip z) = S.f (D.t.map z) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  change disk _ _ (A.φ (beltRadius (flip z).2 • (unit z.2).val)) = _
  rw [A.value,belt_eq (by rwa [norm_flip]),norm_flip,unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

def changeMap : D.t.Replacement S.f := ⟨A.patch,A.patch_flip⟩

lemma patch_center (j : Fin m) (z : Patch q p) :
    A.patch z = center M.a j ↔ j = i ∧ A.b z.1.val = 0 := by
  change disk _ _ (A.φ (beltRadius z.2 • z.1.val)) = _ ↔ _
  rw [disk_center,A.zero,map_smul,smul_eq_zero,or_iff_right (belt_pos _).ne']

lemma map_center (j : Fin m) (z : Patch p q) :
    D.t.map z ∈ S.fibre j ↔ j = i ∧ A.b z.2 = 0 := by
  change S.f _ = _ ↔ _
  rw [A.value,disk_center,A.zero]

lemma transfer_center (j : Fin m) (x : D.t.old) :
    A.changeMap.extend (D.t.keep x) = center M.a j ↔ x.val ∈ S.fibre j := by
  by_cases hx : x.val ∈ range D.t.map
  · obtain ⟨z,hz⟩ := hx
    have hn := D.t.map_mem_old.mp (hz.symm ▸ x.property : D.t.map z ∈ D.t.old)
    rw [show D.t.keep x = D.t.insert (flip z) from
      D.t.keep_eq_insert.mpr ⟨flip_nonzero hn,by rwa [flip_flip hn,eq_comm]⟩,
      A.changeMap.insert,← hz,A.map_center]
    change A.patch (flip z) = _ ↔ _
    rw [A.patch_center]
    change _ ∧ A.b (unit z.2).val = 0 ↔ _
    rw [unit_val hn,map_smul,smul_eq_zero,or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hn))]
  have ho : x.val ∉ D.t.inner := fun ⟨z,_,he⟩ => hx ⟨z,he⟩
  rw [A.changeMap.keep,A.changeMap.adjust_away x ho]
  rfl

end Tangent
end Meridian.Trace.State
end TwoLink.External
