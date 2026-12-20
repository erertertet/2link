module

public import TwoLink.External.MeridianAttach
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Deforming the complement of the disk centers

Interpolate radii in each punctured disk, retaining the angular
coordinate. Continuity across the attaching circles follows by
currying the homotopy and using the final topology on the complement.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Metric Topology Function SurgerySpace
open scoped unitInterval

def radius (R : ℝ) (z : Punctured) (t : I) :=
  (1-t.val)*‖z.val‖ + t.val*R

lemma radius_pos {R : ℝ} (hR : 0 < R) (z : Punctured) (t : I) :
    0 < radius R z t := by
  have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
  rcases t.property.2.eq_or_lt with h|h
  · simpa only [radius,h,sub_self,zero_mul,zero_add,one_mul] using hR
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hz) (mul_nonneg t.property.1 hR.le)

lemma radius_outer (z : Punctured) (t : I) (hz : 1 ≤ ‖z.val‖) :
    1 ≤ radius 1 z t := by
  unfold radius
  nlinarith [t.property.2]

def ray {R : ℝ} (hR : 0 < R) : C(Punctured × I,Punctured) := by
  let f (p : Punctured × I) := radius R p.1 p.2 • (direction p.1).val
  have hc : Continuous f := by unfold f radius; fun_prop
  have hn (p : Punctured × I) : f p ≠ 0 := by
    apply norm_pos_iff.mp
    rw [show f p = _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (radius_pos hR _ _),norm_eq_of_mem_sphere (direction p.1),mul_one]
    exact radius_pos hR _ _
  exact ⟨_,hc.subtype_mk hn⟩

theorem ray_val {R : ℝ} (hR : 0 < R) (z : Punctured) (t : I) :
    (ray hR (z,t)).val = radius R z t • (direction z).val := rfl

theorem ray_unit {R : ℝ} (hR : 0 < R) (z : Punctured) (t : I) :
    unit (ray hR (z,t)).val = unit z.val :=
  unit_smul (direction z) (radius_pos hR z t)

theorem ray_norm {R : ℝ} (hR : 0 < R) (z : Punctured) (t : I) :
    ‖(ray hR (z,t)).val‖ = radius R z t := by
  rw [ray_val,norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos hR _ _),
    norm_eq_of_mem_sphere (direction z),mul_one]

theorem ray_zero {R : ℝ} (hR : 0 < R) (z : Punctured) : ray hR (z,0) = z := by
  apply Subtype.ext
  rw [ray_val]
  change ((1-(0:ℝ))*‖z.val‖ + 0*R) • (unit z.val).val = z.val
  rw [sub_zero,one_mul,zero_mul,add_zero,unit_val (show z.val ≠ 0 from z.property),
    smul_inv_smul₀ (norm_ne_zero_iff.mpr z.property)]

theorem ray_one {R : ℝ} (hR : 0 < R) (z : Punctured) :
    (ray hR (z,1)).val = R • (direction z).val := by simp [ray_val,radius]

variable {B : Type} [TopologicalSpace B] {m : ℕ} (a : Fin m → C(Sphere 1,B))

def track (i : Fin m) : C(Punctured,C(I,Off a)) :=
  ((liftDisk a i).comp (ray zero_lt_one)).curry

lemma track_outer (i : Fin m) (z : Punctured) (hz : 1 ≤ ‖z.val‖) (t : I) :
    track a i z t = liftBase a (a i (unit z.val)) := by
  apply Subtype.ext
  change disk a i (ray zero_lt_one (z,t)).val = base a _
  rw [disk_outer a i (by rw [ray_norm]; exact radius_outer z t hz),ray_unit]

def deformAt : Off a → C(I,Off a)
  | ⟨.old b,_⟩ => ContinuousMap.const I (liftBase a b)
  | ⟨.cell i z,h⟩ => track a i ⟨z.val,by
      intro he
      exact h ⟨i,(congrArg (disk a i) he.symm).trans (inside_eq a i z)⟩⟩

theorem deform_base (b : B) : deformAt a (liftBase a b) = ContinuousMap.const I (liftBase a b) := rfl

theorem deform_disk (i : Fin m) (z : Punctured) : deformAt a (liftDisk a i z) = track a i z := by
  rcases lt_or_ge ‖z.val‖ 1 with hz|hz
  · change deformAt a ⟨disk a i z.val,_⟩ = _
    generalize_proofs h
    revert h
    rw [disk_inner a i hz]
    exact fun _ => rfl
  · have he : liftDisk a i z = liftBase a (a i (unit z.val)) := Subtype.ext (disk_outer a i hz)
    rw [he,deform_base]
    exact ContinuousMap.ext fun t => (track_outer a i z hz t).symm

theorem continuous_deformAt : Continuous (deformAt a) := by
  apply continuous_off a
  · exact ((liftBase a).comp (ContinuousMap.fst : C(B × I,B))).curry.continuous
  exact fun i => (track a i).continuous.congr (fun z => (deform_disk a i z).symm)

theorem deform_start (q : Off a) : deformAt a q 0 = q := by
  rcases cover_off a q with ⟨b,rfl⟩|⟨i,z,rfl⟩
  · rfl
  · rw [deform_disk]
    exact congrArg (liftDisk a i) (ray_zero zero_lt_one z)

theorem deform_end (q : Off a) : deformAt a q 1 = liftBase a (retract a q) := by
  rcases cover_off a q with ⟨b,rfl⟩|⟨i,z,rfl⟩
  · rfl
  · rw [deform_disk]
    apply Subtype.ext
    change disk a i (ray zero_lt_one (z,1)).val =
      base a (retract a ⟨_,disk_off a i z.property⟩)
    rw [retract_disk a i (show z.val ≠ 0 from z.property),ray_one,one_smul,disk_rim]
    rfl

def deformation : ContinuousMap.Homotopy (.id (Off a)) ((liftBase a).comp (retract a)) :=
  ⟨⟨fun p => deformAt a p.2 p.1,((continuous_deformAt a).comp continuous_snd).eval continuous_fst⟩,
    deform_start a,deform_end a⟩

def equivalence : ContinuousMap.HomotopyEquiv (Off a) B where
  toFun := retract a
  invFun := liftBase a
  left_inv := ⟨(deformation a).symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl (.id B)⟩

end TwoLink.External.MeridianAttach
