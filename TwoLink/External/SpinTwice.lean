module

public import TwoLink.External.SpinRotation

/-!
# A smooth extension of two turns

The product of two planar reflections is rotation through twice the
angle between their normals. Move one normal into an extra dimension
inside the disk. We keep the reflections unnormalized in the plane to
allow arbitrary nonzero complex multipliers on the boundary.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Manifold FrameTube FrameTube.Disk
open scoped ContDiff Manifold Topology

variable {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def mirror (l : A →L[ℝ] ℝ) (v : A) : A →L[ℝ] A :=
  l v • ContinuousLinearMap.id ℝ _ - (2 : ℝ) • l.smulRight v

lemma mirror_apply (l : A →L[ℝ] ℝ) (v w : A) : mirror l v w = l v • w - (2*l w) • v := by
  simp [mirror,smul_smul]

lemma mirror_inj {l : A →L[ℝ] ℝ} {v : A} (h : l v ≠ 0) :
    Injective (mirror l v) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [mirror_apply] at hw
  have he := congrArg l hw
  rw [map_sub,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at he
  have hl : l w = 0 := (mul_eq_zero.mp (show l v * l w = 0 by linarith)).resolve_left h
  rw [hl,mul_zero,zero_smul,sub_zero] at hw
  exact (smul_eq_zero.mp hw).resolve_left h

def before (k : ℝ) : ℂ × D →L[ℝ] ℂ × D :=
  (-Complex.conjCLE.toContinuousLinearMap).prodMap (k⁻¹ • ContinuousLinearMap.id ℝ D)

lemma before_inj {k : ℝ} (h : k ≠ 0) :
    Injective (before k : ℂ × D →L[ℝ] ℂ × D) := by
  intro x y he
  exact Prod.ext (Complex.conjCLE.injective (neg_injective (congrArg Prod.fst he)))
    (smul_right_injective D (inv_ne_zero h) (congrArg Prod.snd he))

variable (d : D) (σ : D →L[ℝ] ℝ)

def axis (r : ℂ) (s : ℝ) : ℂ × D := (r,s • d)

def covector (r : ℂ) (s : ℝ) : ℂ × D →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((mul (Complex.conjCLE r)).comp (ContinuousLinearMap.fst ℝ ℂ D))) +
    s • σ.comp (ContinuousLinearMap.snd ℝ ℂ D)

lemma covector_apply (r z : ℂ) (s : ℝ) (w : D) :
    covector σ r s (z,w) = (Complex.conjCLE r * z).re + s * σ w := rfl

lemma covector_axis (h : σ d = 1) (r : ℂ) (s : ℝ) :
    covector σ r s (axis d r s) = Complex.normSq r + s^2 := by
  unfold axis
  rw [covector_apply,map_smul,h,smul_eq_mul,mul_one]
  simp [Complex.mul_re,Complex.normSq_apply,sq]

lemma at_zero (r : ℂ) (hr : r ≠ 0) (z : ℂ) (w : D) :
    mirror (covector σ r 0) (axis d r 0)
        (before (covector σ r 0 (axis d r 0)) (z,w)) = (r^2*z,w) := by
  have hh : covector σ r 0 (axis d r 0) = Complex.normSq r := by
    simp [axis,covector_apply,Complex.mul_re,Complex.normSq_apply]
  rw [mirror_apply,hh]
  change Complex.normSq r • (-Complex.conjCLE z,(Complex.normSq r)⁻¹ • w) -
    (2 * covector σ r 0 (-Complex.conjCLE z,(Complex.normSq r)⁻¹ • w)) • (r,(0:ℝ) • d) = _
  rw [covector_apply,zero_smul,zero_mul,add_zero]
  apply Prod.ext
  · change Complex.normSq r • -Complex.conjCLE z -
      (2 * (Complex.conjCLE r * -Complex.conjCLE z).re) • r = r^2*z
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.real_smul,sq] <;> ring
  · change Complex.normSq r • ((Complex.normSq r)⁻¹ • w) - _ • (0:D) = w
    rw [smul_zero,sub_zero,smul_inv_smul₀ (Complex.normSq_pos.mpr hr).ne']

variable [FiniteDimensional ℝ D]

lemma extra_axis (hd : 0 < Module.finrank ℝ D) :
    ∃ (d : D) (σ : D →L[ℝ] ℝ), σ d = 1 := by
  have := Module.nontrivial_of_finrank_pos hd
  obtain ⟨v,hv⟩ := exists_ne (0:D)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hi : Injective L := fun _ _ h => smul_left_injective ℝ hv h
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L 1,P.toContinuousLinearMap,DFunLike.congr_fun hP 1⟩

theorem complex_square (hd : 0 < Module.finrank ℝ D)
    {r : Sphere 1 → ℂ} (hs : Smooth r) (hn : ∀ x, r x ≠ 0) :
    Extends (fun x => (mul (r x ^ 2)).prodMap (ContinuousLinearMap.id ℝ D)) := by
  obtain ⟨d,σ,hσ⟩ := extra_axis hd
  let R := spread r 0
  let V := fun z => axis d (R z) (bump 1 z)
  let L := fun z => covector σ (R z) (bump 1 z)
  let k := fun z => L z (V z)
  have hR : ContDiff ℝ ∞ R := spread_smooth hs _
  have hV : ContDiff ℝ ∞ V := hR.prodMk ((bump 1).contDiff.smul contDiff_const)
  have hL : ContDiff ℝ ∞ L := by
    apply linear_smooth
    rintro ⟨z,w⟩
    exact (Complex.reCLM.contDiff.comp
      ((Complex.conjCLE.contDiff.comp hR).mul (contDiff_const (c := z)))).add
      ((bump 1).contDiff.mul (contDiff_const (c := σ w)))
  have hk : ContDiff ℝ ∞ k := hL.clm_apply hV
  have hk' (z) : k z ≠ 0 := by
    change covector σ (R z) (bump 1 z) (axis d (R z) (bump 1 z)) ≠ 0
    rw [covector_axis d σ hσ]
    by_cases h : bump 1 z = 0
    · have he : R z = r (angle z) := by simp [R,spread,h]
      rw [h,he,zero_pow (by decide : 2 ≠ 0),add_zero]
      exact (Complex.normSq_pos.mpr (hn _)).ne'
    exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  let B := fun z => (mirror (L z) (V z)).comp (before (k z))
  refine ⟨B,?_,fun z => Match.invertible rfl
    ((mirror_inj (l := L z) (v := V z) (hk' z)).comp (before_inj (hk' z))),?_⟩
  · apply linear_smooth
    intro w
    have hw : ContDiff ℝ ∞ (fun z => before (k z) w) :=
      contDiff_const.prodMk ((hk.inv hk').smul contDiff_const)
    simp only [B,ContinuousLinearMap.comp_apply,mirror_apply]
    exact (hk.smul hw).sub ((contDiff_const.mul (hL.clm_apply hw)).smul hV)
  · intro x
    apply ContinuousLinearMap.ext
    rintro ⟨z,w⟩
    have hb : bump 1 x.val = 0 := (bump 1).zero_of_le_dist (by simp [bump])
    simp only [B,ContinuousLinearMap.comp_apply,k,L,V,R,spread_val,hb]
    exact at_zero d σ (r x) (hn x) z w


theorem square (hd : 0 < Module.finrank ℝ D)
    {r : Sphere 1 → ℂ} (hs : Smooth r) (hn : ∀ x, r x ≠ 0) :
    Extends (fun x => (rotate (r x ^ 2)).prodMap (ContinuousLinearMap.id ℝ D)) := by
  let e := plane.prodCongr (ContinuousLinearEquiv.refl ℝ D)
  exact (Extends.const e.symm).comp ((complex_square hd hs hn).comp (Extends.const e))

theorem twice (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (hd : 0 < Module.finrank ℝ D) :
    Extends (fun x => ((rotation x).comp (rotation x)).prodMap (ContinuousLinearMap.id ℝ D)) := by
  simpa only [rotation,sq,rotate_mul] using square hd unit_smooth unit_ne

end TwoLink.External.Spin
