module

public import TwoLink.External.RoundCircle

/-!
# Signed angular coordinate at each pole

Dividing the horizontal projection by the square root of one plus
the signed vertical projection makes its square exactly the height
deficit from the pole.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Round

open Set Filter Function Topology Manifold Metric NormalForm
open scoped Topology Manifold ContDiff Real

variable {k : Sphere 1}

def den (k x : Sphere 1) : ℝ := 1 + v k * v x

def axis (k x : Sphere 1) : ℝ := u x / √(den k x)

lemma v_sq (h : u k = 0) : v k ^ 2 = 1 := by simpa [h] using unit_sq k

lemma v_ne (h : u k = 0) : v k ≠ 0 := by
  intro hv
  have := v_sq h
  norm_num [hv] at this

lemma den_self (h : u k = 0) : den k k = 2 := by
  unfold den
  rw [← sq,v_sq h]
  norm_num

lemma axis_self (h : u k = 0) : axis k k = 0 := by simp [axis,h]

lemma den_positive (h : u k = 0) : ∀ᶠ x in 𝓝 k, 0 < den k x := by
  have hc : Continuous (den k) := continuous_const.add (continuous_const.mul smooth_v.continuous)
  exact hc.continuousAt.eventually (lt_mem_nhds (show 0 < den k k by rw [den_self h];norm_num))

lemma axis_sq (h : u k = 0) {x : Sphere 1} (hx : 0 < den k x) :
    axis k x ^ 2 = 1 - v k * v x := by
  rw [axis,div_pow,Real.sq_sqrt hx.le,div_eq_iff hx.ne']
  unfold den
  rw [mul_comm (1 - _),← sq_sub_sq,one_pow,mul_pow,v_sq h,one_mul]
  linarith [unit_sq x]

lemma axis_regular {x : Sphere 1} (hx : 0 < den k x) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (axis k) x := by
  let f : ℝ × ℝ → ℝ := fun z => z.1 / √(1+v k*z.2)
  have hs : ContDiffAt ℝ ∞ f (u x,v x) :=
    contDiffAt_fst.div ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).sqrt hx.ne')
      (Real.sqrt_pos.mpr hx).ne'
  exact hs.contMDiffAt.comp x ((smooth_u x).prodMk_space (smooth_v x))

lemma axis_slope (h : u k = 0) : ∃ d : ℝ, d ≠ 0 ∧
    HasDerivAt (fun t => axis k (Curve.rotate t k)) d 0 := by
  have hd : HasDerivAt (fun t => den k (Curve.rotate t k)) (v k * (2*π*u k)) 0 :=
    ((rotate_dv k).const_mul (v k)).const_add 1
  have hp : 0 < den k (Curve.rotate 0 k) := by rw [Curve.rotate_zero,den_self h]; norm_num
  have he := (rotate_du k).div (hd.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  refine ⟨_,?_,he⟩
  simp only [Curve.rotate_zero,h,mul_zero,zero_mul,sub_zero,den_self h]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by positivity) (v_ne h)))
    (by positivity)) (by positivity)

lemma axis_local (h : u k = 0) :
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (axis k) k := by
  let e (t : ℝ) := Curve.rotate t k
  have he := Curve.rotate_local k 0
  have hz : e 0 = k := Curve.rotate_zero _
  have ht : Tendsto e (𝓝 0) (𝓝 k) := by rw [← hz]; exact he.contMDiffAt.continuousAt
  obtain ⟨d,hd,hg⟩ := axis_slope h
  have hj : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (axis k ∘ e) 0 := by
    refine local_inverse (by simp [ModelWithCorners.IsInteriorPoint])
      (by simp [ModelWithCorners.IsInteriorPoint]) ?_ ?_ rfl
    · filter_upwards [ht.eventually (den_positive h)] with t ht'
      exact (axis_regular ht').comp _ (Curve.rotate_local k t).contMDiffAt
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    change HasDerivAt (axis k ∘ e) d 0 at hg
    rw [mfderiv_eq_fderiv,hg.hasFDerivAt.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm.injective.comp
      ((smul_left_injective ℝ hd).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective)
  have hi : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (axis k ∘ e) (he.localInverse (e 0)) := by
    rw [show he.localInverse (e 0) = 0 from he.localInverse_left_inv he.localInverse_mem_target]
    exact hj
  have hl := he.localInverse_isLocalDiffeomorphAt.comp _ _ hi
  have hr : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (axis k) (e 0) := by
    apply Curve.local_congr hl
    filter_upwards [he.localInverse_eventuallyEq_right] with x hx
    exact congrArg (axis k) hx.symm
  rwa [hz] at hr

end TwoLink.External.FibreBody.Height.Round
