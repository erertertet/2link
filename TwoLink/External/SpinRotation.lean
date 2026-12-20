module

public import TwoLink.External.FrameMatch

/-!
# A turn of two columns of a frame

Use the oriented coordinate plane with basis corresponding to 1 and i.
Extension always means a smooth family of invertible maps defined on the
whole plane, restricting to the prescribed loop on the unit circle.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Manifold FrameTube
open scoped ContDiff Manifold Topology

variable {A D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Extends (a : Sphere 1 → A →L[ℝ] F) : Prop :=
  ∃ B : E 2 → A →L[ℝ] F, ContDiff ℝ ∞ B ∧ (∀ z, (B z).IsInvertible) ∧
    ∀ x : Sphere 1, B x.val = a x

lemma Extends.comp {a : Sphere 1 → D →L[ℝ] F} {b : Sphere 1 → A →L[ℝ] D}
    (ha : Extends a) (hb : Extends b) : Extends (fun x => (a x).comp (b x)) := by
  obtain ⟨B,hB,hi,h⟩ := ha
  obtain ⟨C,hC,hj,h'⟩ := hb
  exact ⟨_,hB.clm_comp hC,fun z => (hi z).comp (hj z),fun x => by rw [h,h']⟩

lemma Extends.const (e : A ≃L[ℝ] F) : Extends (fun _ => e.toContinuousLinearMap) :=
  ⟨_,contDiff_const,fun _ => ⟨e,rfl⟩,fun _ => rfl⟩

def plane : E 2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

def unit (x : Sphere 1) : ℂ := plane x.val

lemma unit_smooth : Smooth unit := by
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact plane.contDiff.contMDiff.comp contMDiff_coe_sphere

lemma unit_norm (x : Sphere 1) : ‖unit x‖ = 1 := by
  change ‖Complex.orthonormalBasisOneI.repr.symm x.val‖ = 1
  rw [LinearIsometryEquiv.norm_map]
  simp

lemma unit_ne (x : Sphere 1) : unit x ≠ 0 :=
  norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero)

def mul (c : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c

lemma mul_apply (c z : ℂ) : mul c z = c*z := rfl

lemma mul_smooth : ContDiff ℝ ∞ mul := (ContinuousLinearMap.mul ℝ ℂ).contDiff

lemma mul_invertible {c : ℂ} (hc : c ≠ 0) : (mul c).IsInvertible :=
  Match.invertible rfl fun _ _ h => mul_left_cancel₀ hc h

def rotate (c : ℂ) : E 2 →L[ℝ] E 2 :=
  plane.symm.toContinuousLinearMap.comp ((mul c).comp plane.toContinuousLinearMap)

lemma rotate_apply (c : ℂ) (u : E 2) : plane (rotate c u) = c * plane u :=
  plane.apply_symm_apply _

lemma rotate_smooth : ContDiff ℝ ∞ rotate :=
  contDiff_const.clm_comp (mul_smooth.clm_comp contDiff_const)

lemma rotate_invertible {c : ℂ} (hc : c ≠ 0) : (rotate c).IsInvertible :=
  Match.invertible rfl (plane.symm.injective.comp
    ((mul_invertible hc).injective.comp plane.injective))

lemma rotate_one : rotate 1 = ContinuousLinearMap.id ℝ (E 2) := by
  apply ContinuousLinearMap.ext
  intro u
  exact plane.injective (by rw [rotate_apply,one_mul]; rfl)

lemma rotate_mul (b c : ℂ) : rotate (b*c) = (rotate b).comp (rotate c) := by
  apply ContinuousLinearMap.ext
  intro u
  apply plane.injective
  rw [ContinuousLinearMap.comp_apply,rotate_apply,rotate_apply,rotate_apply,mul_assoc]

def rotation (x : Sphere 1) := rotate (unit x)

lemma rotation_smooth : Smooth rotation := rotate_smooth.contMDiff.comp unit_smooth

lemma rotation_invertible (x : Sphere 1) : (rotation x).IsInvertible :=
  rotate_invertible (unit_ne _)

def twist (a : Sphere 1 → E 2 × D →L[ℝ] F) (x : Sphere 1) :=
  (a x).comp ((rotation x).prodMap (ContinuousLinearMap.id ℝ D))

lemma twist_smooth {a : Sphere 1 → E 2 × D →L[ℝ] F} (ha : Smooth a) :
    Smooth (twist a) :=
  ha.clm_comp (rotation_smooth.clm_prodMap contMDiff_const)

lemma twist_invertible {a : Sphere 1 → E 2 × D →L[ℝ] F} {x}
    (ha : (a x).IsInvertible) : (twist a x).IsInvertible := by
  obtain ⟨e,he⟩ := rotation_invertible x
  exact ha.comp ⟨e.prodCongr (ContinuousLinearEquiv.refl ℝ D),by rw [← he]; rfl⟩

lemma smooth_mul {a b : Sphere 1 → ℂ} (ha : Smooth a) (hb : Smooth b) :
    Smooth (fun x => a x * b x) :=
  (mul_smooth.contMDiff.comp ha).clm_apply hb

lemma smooth_inv {a : Sphere 1 → ℂ} (ha : Smooth a) (hn : ∀ x, a x ≠ 0) :
    Smooth (fun x => (a x)⁻¹) := by
  have hi (x) : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (a x) := contDiffAt_id.inv (hn x)
  exact fun x => (hi x).contMDiffAt.comp x (ha x)

end TwoLink.External.Spin
