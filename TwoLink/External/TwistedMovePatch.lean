module

public import TwoLink.External.TwistedMoveAngle
public import TwoLink.External.TwistedHeight

/-!
# The diffeomorphism into the inserted tube

Keep the rotated plane coordinate fixed and reflect the circle
coordinate in a smooth phase. Off the new core this amounts to a
rotation on the original side of the surgery.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Twisted

open Set Function Filter Topology Manifold SurgerySpace Spin
open scoped ContDiff Manifold

def mirror (z : Patch 1 1) : Patch 1 1 :=
  (vector (correction (plane z.2) / phase z.1),z.2)

lemma mirror_twice (z : Patch 1 1) : mirror (mirror z) = z := by
  simp [mirror,phase_vector,div_div_cancel,vector_phase]

lemma mirror_smooth : ContMDiff (Model 1 1) (Model 1 1) ∞ mirror :=
  (Curve.vector_smooth.comp ((correction_smooth.comp (plane.contDiff.contMDiff.comp
    contMDiff_snd)).div (Curve.phase_smooth.comp contMDiff_fst))).prodMk contMDiff_snd

def reflect : Patch 1 1 ≃ₘ⟮Model 1 1,Model 1 1⟯ Patch 1 1 where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_twice
  right_inv := mirror_twice
  contMDiff_toFun := mirror_smooth
  contMDiff_invFun := mirror_smooth

def incoming := reflect.trans turnDiffeo.symm

lemma incoming_turn (z : Patch 1 1) : turn (incoming z) = mirror z :=
  turnDiffeo.apply_symm_apply _

lemma incoming_snd (z : Patch 1 1) : (turn (incoming z)).2 = z.2 := by
  rw [incoming_turn];rfl

lemma incoming_norm (z : Patch 1 1) : ‖(incoming z).2‖ = ‖z.2‖ := by
  rw [← turn_norm,incoming_snd]

def shift (z : Patch 1 1) : Patch 1 1 :=
  (vector (phase z.1 * factor (plane z.2)),z.2)

lemma shift_eq {z : Patch 1 1} (he : factor (plane z.2) = 1) : shift z = z := by
  simp [shift,he,vector_phase]

lemma shift_surj (z : Patch 1 1) : ∃ u, shift u = z :=
  ⟨(vector (phase z.1 / factor (plane z.2)),z.2),by
    simp [shift,phase_vector,div_mul_cancel,vector_phase]⟩

lemma phase_unit {v : E 2} (hv : v ≠ 0) : phase (SurgerySpace.unit v) = ray (plane v) := by
  apply Subtype.ext
  have h : plane v ≠ 0 := (map_ne_zero_iff _ plane.injective).mpr hv
  change plane (SurgerySpace.unit v).val = (ray (plane v) : ℂ)
  rw [unit_val hv,map_smul,Complex.real_smul,Complex.ofReal_inv,ray_coe h,plane_norm,
    div_eq_inv_mul]

lemma ray_turn {z : Patch 1 1} (hz : z.2 ≠ 0) :
    ray (plane (turn z).2) = phase z.1 * ray (plane z.2) := by
  apply Subtype.ext
  have h₁ : plane (turn z).2 ≠ 0 := (map_ne_zero_iff _ plane.injective).mpr
    (norm_ne_zero_iff.mp ((turn_norm z).trans_ne (norm_ne_zero_iff.mpr hz)))
  have h₂ : plane z.2 ≠ 0 := (map_ne_zero_iff _ plane.injective).mpr hz
  rw [ray_coe h₁,Circle.coe_mul,ray_coe h₂,plane_norm,turn_norm,plane_norm]
  change plane (rotate (Spin.unit z.1) z.2) / _ = Spin.unit z.1 * _
  rw [rotate_apply,mul_div_assoc]

lemma mirror_eq {z u : Patch 1 1} (hz : z.2 ≠ 0) (he : turn u = shift z) :
    mirror z = turn (SurgerySpace.flip u) := by
  have hu : u.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [← turn_norm,he];exact norm_ne_zero_iff.mpr hz)
  have hv : (turn u).2 = z.2 := show (turn u).2 = (shift z).2 from congrArg Prod.snd he
  have hh : u.1 = vector (phase z.1 * factor (plane z.2)) := congrArg Prod.fst he
  have hm := ray_turn hu
  rw [hv,hh,phase_vector] at hm
  apply Prod.ext
  · change vector (correction (plane z.2) / phase z.1) = SurgerySpace.unit u.2
    rw [← vector_phase (SurgerySpace.unit u.2),phase_unit hu,correction,hm]
    congr 1
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [turn_flip,hv]
  rfl

lemma incoming_flip {z : Patch 1 1} (hz : z.2 ≠ 0) :
    incoming z = SurgerySpace.flip (turnDiffeo.symm (shift z)) :=
  turnDiffeo.injective ((incoming_turn z).trans (mirror_eq hz (turnDiffeo.apply_symm_apply _)))

end TwoLink.External.Twisted
