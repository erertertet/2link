module

public import TwoLink.External.DiskEquator
public import TwoLink.External.PolarDifferential

/-!
# A common parametrized unlink in the cutting sphere

Take disjoint latitudes in a single equatorial three-sphere. The free
fifth coordinate allows orientation reversal without moving the link.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Puncture

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Polar

abbrev Base := E 3 × ℝ
abbrev Body := Base × ℝ

def frame : Body ≃L[ℝ] E 5 :=
  ((stack 3).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (stack 4)

lemma frame_apply (z : E 3) (s t : ℝ) :
    frame ((z,s),t) = stack 4 (stack 3 (z,s),t) := rfl

lemma frame_sq (x : Body) :
    ‖frame x‖ ^ 2 = ‖x.1.1‖ ^ 2 + x.1.2 ^ 2 + x.2 ^ 2 := by
  obtain ⟨⟨z,s⟩,t⟩ := x
  rw [frame_apply,stack_norm_sq,stack_norm_sq]

lemma frame_bound {x : Body} (h : ‖frame x‖ ≤ 1) :
    ‖x.1.1‖ ≤ 1 ∧ |x.1.2| ≤ 1 ∧ |x.2| ≤ 1 := by
  have he := frame_sq x
  have hn := norm_nonneg (frame x)
  have ha := sq_nonneg ‖x.1.1‖
  have hb := sq_nonneg x.1.2
  have hc := sq_nonneg x.2
  refine ⟨by nlinarith,abs_le.mpr ⟨by nlinarith,by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩

variable {m : ℕ}

def slope (i : Fin m) : ℝ := i.val

lemma slope_inj : Injective (slope (m := m)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℝ) h)

def scale (i : Fin m) : ℝ := (Real.sqrt (1 + slope i ^ 2))⁻¹

lemma scale_pos (i : Fin m) : 0 < scale i := by unfold scale; positivity

lemma scale_le (i : Fin m) : scale i ≤ 1 := by
  unfold scale
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (slope i)])

lemma scale_sq (i : Fin m) : (1 + slope i ^ 2) * scale i ^ 2 = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

def latitude (i : Fin m) (x : Sphere 2) : Body :=
  ((scale i • x.val, slope i * scale i),0)

lemma latitude_norm (i : Fin m) (x : Sphere 2) : ‖frame (latitude i x)‖ = 1 := by
  have h : ‖frame (latitude i x)‖ ^ 2 = 1 := by
    rw [frame_sq]
    simp only [latitude,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos i),
      show ‖x.val‖ = 1 by simp,mul_one]
    nlinarith [scale_sq i]
  nlinarith [norm_nonneg (frame (latitude i x))]

def layer (i : Fin m) (x : Sphere 2) : Sphere 4 :=
  ⟨frame (latitude i x),by simp [latitude_norm]⟩

lemma layer_inj {i j : Fin m} {x y} (he : layer i x = layer j y) : i = j ∧ x = y := by
  have h : latitude i x = latitude j y := frame.injective (congrArg Subtype.val he)
  simp only [latitude,Prod.mk.injEq,and_true] at h
  have hz := congrArg norm h.1
  have hs : scale i = scale j := by
    simpa [norm_smul,abs_of_pos (scale_pos i),abs_of_pos (scale_pos j)] using hz
  have ht := h.2
  rw [hs] at ht
  have hij := slope_inj (mul_right_cancel₀ (scale_pos j).ne' ht)
  subst i
  exact ⟨rfl,Subtype.ext (smul_right_injective _ (scale_pos j).ne'
    h.1)⟩

local instance : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : Fact (Module.finrank ℝ (E 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩

lemma layer_smooth (i : Fin m) : ContMDiff (𝓡 2) (𝓡 4) ∞ (layer i) := by
  have h : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x : Sphere 2 => x.val) :=
    contMDiff_coe_sphere
  let f : E 3 → E 5 := fun z => frame ((scale i • z,slope i * scale i),0)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  exact (hf.contMDiff.comp h).codRestrict_sphere (fun x => (layer i x).property)

lemma layer_diff (i : Fin m) (x : Sphere 2) : IsDiffImmersionAt (𝓡 2) (𝓡 4) (layer i) x := by
  let f : E 5 → E 3 := fun y => (scale i)⁻¹ • (frame.symm y).1.1
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun z : Sphere 4 => f z.val) :=
    hf.contMDiff.comp contMDiff_coe_sphere
  apply IsDiffImmersionAt.of_comp ((layer_smooth i x).mdifferentiableAt (by simp))
    ((hg _).mdifferentiableAt (by simp))
  have hu : IsDiffImmersionAt (𝓡 2) (𝓡 3) (fun z : Sphere 2 => z.val) x :=
    by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      convert! injective_mvfderiv_subtypeVal_sphere (n := 2) x
  apply hu.congr
  exact Eventually.of_forall fun z => by
    change (scale i)⁻¹ • (frame.symm (frame (latitude i z))).1.1 = z.val
    rw [frame.symm_apply_apply]
    exact inv_smul_smul₀ (scale_pos i).ne' _

lemma layer_embedding (i : Fin m) : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (layer i) := by
  refine ⟨immersion_of_pointwise fun x => ?_,((layer_smooth i).continuous.isClosedEmbedding
    fun _ _ h => (layer_inj h).2).isEmbedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall (layer_smooth i)) (layer_diff i x) ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩

def unlink (m : ℕ) : TwoLink m where
  component := layer
  smoothEmbedding := layer_embedding
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    exact hij (layer_inj he.symm).1

lemma reverse_layer (i : Fin m) (x : Sphere 2) :
    Polar.reverse 4 (((unlink m).component i x).val) = ((unlink m).component i x).val :=
  reverse_stack _

end TwoLink.External.Puncture
