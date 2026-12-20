module

public import TwoLink.External.RoundCircle
public import TwoLink.External.TwistedHeight

/-!
# The level framing and the only possible new critical points

Angular differentiation detects all nonpolar points. At a pole the
radial derivative is nonzero everywhere except the centre of the disk.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace Round
open scoped Topology Manifold ContDiff Real

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

def g (z : Patch 1 1) : ℝ := c + T.W.δ * (radius z.2 * v z.1)

lemma g_smooth : ContMDiff (Model 1 1) 𝓘(ℝ,ℝ) ∞ T.g := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × ℝ => c + T.W.δ * (q.1 * q.2)) := by fun_prop
  exact h.contMDiff.comp ((radius_smooth.contMDiff.comp contMDiff_snd).prodMk_space
    (smooth_v.comp contMDiff_fst))

lemma g_inside {z : Patch 1 1} (hz : ‖z.2‖ < 2) : T.g z ∈ Ioo 0 1 := by
  apply T.within
  rw [abs_mul,abs_of_pos (positive z.2)]
  exact (mul_le_of_le_one_right (positive z.2).le (v_le z.1)).trans_lt
    (high (norm_nonneg _) hz)

lemma g_match (z : Patch 1 1) (hz : 1 ≤ ‖z.2‖) (ht : ‖z.2‖ ≤ 3) :
    T.g z = H.f (T.site.t.map (flip z)) := by
  rw [T.near _ (by rwa [norm_flip]),g,far hz]
  change _ = c + T.W.δ * (Spin.plane (‖z.2‖ • z.1.val)).im
  rw [map_smul,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rfl

def roundEdit : T.site.Edit H where
  g := T.g
  smooth z _ := T.g_smooth z
  inside _ h := T.g_inside h
  agree z h k := T.g_match z h.le (by linarith)
  clear z _ := T.clear z

lemma angular {z : Patch 1 1} (hz : z ∈ T.roundEdit.added) : u z.1 = 0 := by
  by_contra h
  let γ : ℝ → Patch 1 1 := fun t => (Curve.rotate t z.1,z.2)
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) (Model 1 1) ∞ γ 0 :=
    (Curve.rotate_local z.1 0).contMDiffAt.prodMk contMDiffAt_const
  have he : γ 0 = z := by simp [γ]
  have hd : HasDerivAt (T.g ∘ γ) (T.W.δ * (radius z.2 * (2*π*u z.1))) 0 :=
    (((rotate_dv z.1).const_mul (radius z.2)).const_mul T.W.δ).const_add c
  exact path_test (T.g_smooth z) hγ he hd
    (mul_ne_zero T.W.pos.ne' (mul_ne_zero (positive _).ne'
      (mul_ne_zero (by positivity) h))) hz.2

lemma central {z : Patch 1 1} (hz : z ∈ T.roundEdit.added) : z.2 = 0 := by
  by_contra h
  let γ : ℝ → Patch 1 1 := fun t => (z.1,(1+t) • z.2)
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) (Model 1 1) ∞ γ 0 :=
    contMDiffAt_const.prodMk ((contMDiffAt_const.add contMDiffAt_id).smul contMDiffAt_const)
  have he : γ 0 = z := by simp [γ]
  have hv : v z.1 ≠ 0 := by
    intro hv
    have := unit_sq z.1
    rw [hv,T.angular hz] at this
    norm_num at this
  have hd : HasDerivAt (T.g ∘ γ) (T.W.δ * (deriv r ‖z.2‖ * ‖z.2‖ * v z.1)) 0 :=
    (((radial z.2).mul_const (v z.1)).const_mul T.W.δ).const_add c
  exact path_test (T.g_smooth z) hγ he hd
    (mul_ne_zero T.W.pos.ne' (mul_ne_zero (mul_ne_zero
      (slope (norm_pos_iff.mpr h)).ne' (norm_ne_zero_iff.mpr h)) hv)) hz.2

theorem candidates {z : Patch 1 1} (hz : z ∈ T.roundEdit.added) :
    z = (south,0) ∨ z = (north,0) :=
  (poles (T.angular hz)).symm.imp (fun h => Prod.ext h (T.central hz))
    (fun h => Prod.ext h (T.central hz))

lemma upper_value : T.roundEdit.g (north,0) = c + T.W.δ/2 := by
  change T.g _ = _
  simp [g,radius_zero]
  ring

lemma lower_value : T.roundEdit.g (south,0) = c - T.W.δ/2 := by
  change T.g _ = _
  simp [g,radius_zero]
  ring

end TwoLink.External.FibreBody.Height.Horizontal
