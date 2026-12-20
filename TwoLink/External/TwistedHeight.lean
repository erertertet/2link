module

public import TwoLink.External.HorizontalTube

/-!
# The once-twisted filling is regular

Rotation identifies the old normal coordinate with a smooth plane
coordinate on the new torus, even at the new core. Its imaginary
part extends the vertical coordinate without a critical point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Function Filter Topology Manifold Metric Morse SurgerySpace
open scoped Topology Manifold ContDiff

namespace SurgerySpace

lemma path_test {z : Patch 1 1} {f : Patch 1 1 → ℝ} {γ : ℝ → Patch 1 1} {a : ℝ}
    (hf : ContMDiffAt (Model 1 1) 𝓘(ℝ,ℝ) ∞ f z)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (Model 1 1) ∞ γ 0) (hz : γ 0 = z)
    (hd : HasDerivAt (f ∘ γ) a 0) (ha : a ≠ 0) : mvfderiv (Model 1 1) f z ≠ 0 := by
  subst z
  intro h
  have he := mvfderiv_comp 0 (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [h,ContinuousLinearMap.zero_comp,mvfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at he
  have hv := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1)
  exact ha (by simpa using hv)

end SurgerySpace

namespace Spin

lemma turn_flip (z : Patch 1 1) : (turn (flip z)).2 = (turn z).2 := by
  by_cases hz : z.2 = 0
  · simp [turn,SurgerySpace.flip,hz]
  apply plane.injective
  change plane (rotate (plane (SurgerySpace.unit z.2).val) (‖z.2‖ • z.1.val)) =
    plane (rotate (plane z.1.val) z.2)
  rw [rotate_apply,rotate_apply,unit_val hz,map_smul,map_smul,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp

def vertical (z : Patch 1 1) (t : ℝ) : Patch 1 1 :=
  turnDiffeo.symm (z.1,(turn z).2 + t • plane.symm Complex.I)

lemma vertical_zero (z : Patch 1 1) : vertical z 0 = z := by
  rw [vertical,zero_smul,add_zero]
  exact turnDiffeo.symm_apply_apply z

lemma vertical_smooth (z : Patch 1 1) :
    ContMDiff 𝓘(ℝ,ℝ) (Model 1 1) ∞ (vertical z) :=
  turnDiffeo.symm.contMDiff_toFun.comp
    (contMDiff_const.prodMk (contMDiff_const.add (contMDiff_id.smul contMDiff_const)))

lemma vertical_im (z : Patch 1 1) (t : ℝ) :
    (plane (turn (vertical z t)).2).im = (plane (turn z).2).im + t := by
  change (plane (turnDiffeo (vertical z t)).2).im = _
  rw [vertical,turnDiffeo.apply_symm_apply]
  simp [map_smul,Complex.real_smul]

end Spin

namespace FibreBody.Height.Horizontal

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma within {u : ℝ} (hu : |u| < 2) : c + T.W.δ*u ∈ Ioo 0 1 := by
  have h : |T.W.δ*u| < T.W.δ*2 := by
    rw [abs_mul,abs_of_pos T.W.pos]
    exact mul_lt_mul_of_pos_left hu T.W.pos
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor <;> linarith [T.W.lo,T.W.hi,T.W.pos]

def twistedEdit : T.site.twisted.Edit H where
  g z := c + T.W.δ*(Spin.plane (Spin.turn z).2).im
  smooth z _ := by
    have h : ContDiff ℝ ∞ (fun v : E 2 => c + T.W.δ * (Spin.plane v).im) :=
      contDiff_const.add (contDiff_const.mul (Complex.imCLM.contDiff.comp Spin.plane.contDiff))
    exact h.contDiffAt.contMDiffAt.comp z (Spin.turnDiffeo.contMDiff_toFun z).snd
  inside z hz := T.within ((Spin.im_le _).trans_lt (by rwa [Spin.turn_norm]))
  agree z _ hz := by
    change _ = H.f (T.site.t.map (Spin.turn (flip z)))
    rw [T.near _ (by rw [Spin.turn_norm,norm_flip]; linarith),Spin.turn_flip]
  clear z _ := T.clear (Spin.turn z)

lemma no_added : T.twistedEdit.added = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  have hd : HasDerivAt (T.twistedEdit.g ∘ Spin.vertical z) T.W.δ 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).const_add
      (Spin.plane (Spin.turn z).2).im).const_mul T.W.δ).const_add c)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards with t
    change c + T.W.δ*(Spin.plane (Spin.turn (Spin.vertical z t)).2).im = _
    rw [Spin.vertical_im]
  exact path_test (T.twistedEdit.smooth z hz.1) (Spin.vertical_smooth z 0)
    (Spin.vertical_zero z) hd T.W.pos.ne' hz.2

lemma twistedValid : T.twistedEdit.Valid := Site.Edit.valid_of_empty T.no_added

def twistedHeight : T.site.twisted.result.Height := T.twistedValid.height

theorem twisted_points : points 3 T.twistedHeight.f T.site.twisted.result.K =
    T.site.twisted.t.transfer '' points 3 H.f B.K := by
  change points 3 T.twistedEdit.f _ = _
  rw [T.twistedEdit.points_eq,T.no_added,image_empty,union_empty]

theorem twisted_transfer {x : B.X} (hx : x ∈ T.site.twisted.t.old) :
    T.twistedHeight.f (T.site.twisted.t.transfer x) = H.f x := by
  by_cases hh : x ∈ T.site.twisted.far
  · exact T.twistedEdit.transfer hh
  obtain ⟨z,⟨-,hz⟩,rfl⟩ := not_not.mp hh
  have hv := T.site.twisted.t.map_mem_old.mp hx
  have hn := mem_closedBall_zero_iff.mp hz
  rw [T.site.twisted.t.transfer_map hv]
  change T.twistedEdit.f _ = H.f (T.site.t.map (Spin.turn z))
  rw [T.twistedEdit.insert (by rw [norm_flip]; linarith),
    T.near _ (by rw [Spin.turn_norm]; linarith)]
  change c + T.W.δ*(Spin.plane (Spin.turn (flip z)).2).im = _
  rw [Spin.turn_flip]

end FibreBody.Height.Horizontal
end TwoLink.External
