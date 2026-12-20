module

public import TwoLink.External.HollowCollar
public import TwoLink.External.Sphere

/-!
# A deformation and a marking of the hollow ball

Radial projection from the center of the hole is a homotopy
equivalence. To obtain a marking that fixes both end parameters,
interpolate the center of projection from the hole center to zero.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hollow

open scoped unitInterval
open Function Set Metric SurgerySpace Ambient

variable (H : Hollow)

lemma nonzero (z : H.region) : z.val - H.p ≠ 0 :=
  norm_pos_iff.mp (H.pos.trans_le (H.mem_region.mp z.property).2)

def project : C(H.region,Sphere 4) where
  toFun z := unit (z.val - H.p)
  continuous_toFun := continuous_iff_continuousAt.mpr fun z =>
    (unit_smooth (H.nonzero z)).continuousAt.comp (f := (fun z : H.region => z.val - H.p))
      (x := z) (continuous_subtypeVal.sub continuous_const).continuousAt

lemma radial_eq (z : H.region) : ‖z.val-H.p‖ • (H.project z).val = z.val - H.p := by
  change ‖z.val-H.p‖ • (unit (z.val-H.p)).val = _
  rw [unit_val (H.nonzero z),smul_inv_smul₀ (norm_ne_zero_iff.mpr (H.nonzero z))]

def move (w : I × H.region) : E 5 :=
  H.p + ((1-(w.1 : ℝ))*H.r + (w.1 : ℝ)*‖w.2.val-H.p‖) • (H.project w.2).val

lemma move_cont : Continuous H.move := by
  unfold move
  fun_prop

lemma move_mem (w : I × H.region) : H.move w ∈ H.region := by
  have h₀ := w.1.property.1
  have h₁ := w.1.property.2
  have hr : H.r ≤ (1-(w.1 : ℝ))*H.r + (w.1 : ℝ)*‖w.2.val-H.p‖ := by
    nlinarith [mul_le_mul_of_nonneg_left (H.mem_region.mp w.2.property).2 h₀]
  apply H.mem_region.mpr
  constructor
  · have he : H.move w = (1-(w.1 : ℝ)) • (H.p + H.r • (H.project w.2).val) +
        (w.1 : ℝ) • w.2.val := by
      simp only [move,add_smul,mul_smul,H.radial_eq]
      module
    rw [he,← mem_closedBall_zero_iff]
    exact convex_closedBall _ _ (H.inner_mem (H.project w.2)).1 w.2.property.1
      (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)
  rw [move,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (H.pos.le.trans hr),
    norm_eq_of_mem_sphere,mul_one]
  exact hr

def equivalence : ContinuousMap.HomotopyEquiv H.region (Sphere 4) where
  toFun := H.project
  invFun := H.outgoing.endMap
  left_inv := by
    refine ⟨⟨⟨_,H.move_cont.subtype_mk H.move_mem⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      change H.move (0,z) = H.outgoing.c (H.project z,0)
      simp [move,H.outgoing_zero]
    intro z
    apply Subtype.ext
    change H.move (1,z) = z.val
    simp [move,H.radial_eq]
  right_inv := by
    have he : H.project.comp H.outgoing.endMap = ContinuousMap.id (Sphere 4) := by
      ext x : 1
      change unit (H.outgoing.c (x,0) - H.p) = x
      rw [H.outgoing_zero,add_sub_cancel_left,unit_smul _ H.pos]
    rw [he]

theorem simple : SimplyConnectedSpace H.region := by
  have : SimplyConnectedSpace (Sphere 4) := simplyConnected_sphere (by decide)
  exact H.equivalence.simplyConnectedSpace

def offset (p : E 5) : E 5 := p - min 1 (2-2*‖p‖) • H.p

lemma offset_small {z : E 5} (hz : ‖z‖ ≤ 1/2) : H.offset z = z-H.p := by
  rw [offset,min_eq_left (by linarith),one_smul]

lemma offset_nonzero (z : H.region) : H.offset z.val ≠ 0 := by
  rcases le_or_gt ‖z.val‖ (1/2) with h|h
  · rw [H.offset_small h]
    exact H.nonzero z
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  have hh : 0 ≤ 2-2*‖z.val‖ := by linarith [(H.mem_region.mp z.property).1]
  rw [norm_smul,min_eq_right (by linarith),Real.norm_of_nonneg hh]
  nlinarith [H.small,norm_nonneg H.p]

def mark : C(H.region,Sphere 4) where
  toFun z := unit (H.offset z.val)
  continuous_toFun := by
    have hc : Continuous (fun z : H.region => H.offset z.val) := by unfold offset; fun_prop
    exact continuous_iff_continuousAt.mpr fun z =>
      (unit_smooth (H.offset_nonzero z)).continuousAt.comp
        (f := (fun z : H.region => H.offset z.val)) (x := z) hc.continuousAt

lemma left (x : Sphere 4) : H.mark (H.incoming.endMap x) = x := by
  change unit (H.offset (H.incoming.c (x,0))) = x
  rw [H.incoming_zero,offset,norm_eq_of_mem_sphere,mul_one,sub_self,min_eq_right zero_le_one,
    zero_smul,sub_zero]
  simpa using unit_smul x (by norm_num : (0:ℝ) < 1)

lemma right (x : Sphere 4) : H.mark (H.outgoing.endMap x) = x := by
  change unit (H.offset (H.outgoing.c (x,0))) = x
  have hs : ‖H.p + H.r • x.val‖ ≤ 1/2 := by
    linarith [norm_le_norm_sub_add (H.p + H.r • x.val) H.p,H.inner_dist x,H.small,H.bound]
  rw [H.outgoing_zero,H.offset_small hs,add_sub_cancel_left,unit_smul _ H.pos]

def body : Cobordism (Sphere 4) where
  Y := E 5
  hausdorff := inferInstance
  countable := inferInstance
  smooth := inferInstance
  region := H.region
  compact := H.compact
  simple := H.simple
  incoming := H.incoming
  outgoing := H.outgoing
  separate := H.separate
  boundary := H.boundary
  mark := H.mark
  left := H.left
  right := H.right

end TwoLink.External.Hollow
