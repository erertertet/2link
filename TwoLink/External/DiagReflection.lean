module

public import TwoLink.External.DiagExchange

/-!
# Coordinate reflection on a sphere

Remove a pair of opposite poles. On the intersection of the two
punctured charts some other coordinate stays nonzero. Varying a single
coordinate multiplier from one to minus one and normalizing therefore
gives a homotopy from the identity to reflection on the intersection.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag.Reflection

open Singular Set
open Singular.SphereCharts (Space chart)
open scoped unitInterval

variable {n : ℕ} (i : Fin (n+1))

def stretch (a : ℝ) (v : Space (n+1)) : Space (n+1) :=
  WithLp.toLp 2 fun j => if j = i then a * v j else v j

lemma stretch_apply (a : ℝ) (v : Space (n+1)) (j : Fin (n+1)) :
    stretch i a v j = if j = i then a * v j else v j := rfl

lemma stretch_cont : Continuous fun t : ℝ × Space (n+1) => stretch i t.1 t.2 := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro j
  have h := (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) j).comp
    (continuous_snd (X := ℝ))
  by_cases hj : j = i
  · simp only [ite_eq_left hj]; exact continuous_fst.mul h
  · simp only [ite_eq_right hj]; exact h

lemma norm_stretch (v : Space (n+1)) : ‖stretch i (-1) v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [stretch_apply]
  split <;> simp

lemma stretch_mem (x : Sphere n) :
    stretch i (-1) x.val ∈ Metric.sphere (0 : Space (n+1)) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_stretch]
  exact mem_sphere_zero_iff_norm.mp x.property

def flip : C(Sphere n,Sphere n) :=
  ⟨fun x => ⟨stretch i (-1) x.val,stretch_mem i x⟩,
    ((stretch_cont i).comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk
      (stretch_mem i)⟩

lemma flip_apply (x : Sphere n) (j : Fin (n+1)) :
    (flip i x).val j = if j = i then -(x.val j) else x.val j := by
  change stretch i (-1) x.val j = _
  rw [stretch_apply,neg_one_mul]

lemma flip_flip (x : Sphere n) : flip i (flip i x) = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  rw [flip_apply,flip_apply]
  split <;> simp_all

def axis : Sphere n :=
  ⟨EuclideanSpace.single i 1,by rw [mem_sphere_zero_iff_norm]; simp⟩

lemma flip_axis : flip i (axis i) = -axis i := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  rw [flip_apply,coe_neg_sphere,PiLp.neg_apply]
  by_cases h : j = i <;> simp [h,axis]

def cover : Cover (Sphere n) where
  U := {axis i}ᶜ
  V := {-axis i}ᶜ
  ou := isOpen_compl_singleton
  ov := isOpen_compl_singleton
  cover x := by
    by_cases hx : x = axis i
    · subst x
      exact Or.inr (ne_neg_of_mem_sphere ℝ one_ne_zero (axis i))
    · exact Or.inl hx

instance contractibleU : ContractibleSpace (cover i).U := (chart (axis i)).contractibleSpace

instance contractibleV : ContractibleSpace (cover i).V := (chart (-axis i)).contractibleSpace

theorem exchange : Exchange (cover i) (flip i) where
  uv x hx he := hx ((flip_flip i x).symm.trans (by
    rw [show flip i x = -axis i from he,← flip_axis,flip_flip]))
  vu x hx he := hx ((flip_flip i x).symm.trans (by
    rw [show flip i x = axis i from he,flip_axis]))

lemma other (x : (cover i).W) : ∃ j, j ≠ i ∧ x.val.val j ≠ 0 := by
  by_contra! h
  have e : x.val.val = EuclideanSpace.single i (x.val.val i) := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj,h j hj]
  have hnorm : |x.val.val i| = 1 := by
    have hn := mem_sphere_zero_iff_norm.mp x.val.property
    rw [e] at hn
    simpa only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs] using hn
  rcases (abs_eq zero_le_one).mp hnorm with h | h
  · rw [h] at e
    exact x.property.1 (Subtype.ext e)
  · rw [h] at e
    apply x.property.2
    change x.val = -axis i
    apply Subtype.ext
    rw [e,coe_neg_sphere]
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [axis,hj]

abbrev Cylinder := I × (cover i).W

def deformation (t : Cylinder i) := stretch i (1 - 2 * t.1.val) t.2.val.val

lemma deformation_cont : Continuous (deformation i) :=
  (stretch_cont i).comp ((continuous_const.sub
    (continuous_const.mul continuous_fst.subtypeVal)).prodMk continuous_snd.subtypeVal.subtypeVal)

lemma other_deformation (t : Cylinder i) : ∃ j, j ≠ i ∧ deformation i t j ≠ 0 := by
  obtain ⟨j,hj,h⟩ := other i t.2
  exact ⟨j,hj,by rw [deformation,stretch_apply,ite_eq_right hj]; exact h⟩

lemma deformation_ne (t : Cylinder i) : deformation i t ≠ 0 := by
  obtain ⟨j,_,h⟩ := other_deformation i t
  intro he
  exact h (by rw [he]; rfl)

def unit (t : Cylinder i) : Sphere n :=
  ⟨‖deformation i t‖⁻¹ • deformation i t,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (deformation_ne i t))]⟩

lemma unit_mem (t : Cylinder i) : unit i t ∈ (cover i).W := by
  obtain ⟨j,hj,h⟩ := other_deformation i t
  have hn : (unit i t).val j ≠ 0 := by
    rw [unit,PiLp.smul_apply,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (deformation_ne i t))) h
  constructor
  · intro he
    apply hn
    rw [show unit i t = axis i from he]
    simp [axis,hj]
  · intro he
    apply hn
    rw [show unit i t = -axis i from he]
    simp [axis,hj]

def homotopy : ContinuousMap.Homotopy (.id (cover i).W) (exchange i).overlap where
  toFun t := ⟨unit i t,unit_mem i t⟩
  continuous_toFun :=
    (((((deformation_cont i).norm.inv₀ fun t => norm_ne_zero_iff.mpr (deformation_ne i t)).smul
      (deformation_cont i))).subtype_mk _).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    have e : deformation i (0,x) = x.val.val := by
      apply PiLp.ext
      intro j
      simp [deformation,stretch_apply]
    change ‖deformation i (0,x)‖⁻¹ • deformation i (0,x) = x.val.val
    rw [e,mem_sphere_zero_iff_norm.mp x.val.property,inv_one,one_smul]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    have e : deformation i (1,x) = (flip i x.val).val := by
      change stretch i (1 - 2 * (1 : ℝ)) _ = stretch i (-1) _
      norm_num
    change ‖deformation i (1,x)‖⁻¹ • deformation i (1,x) = (flip i x.val).val
    rw [e,mem_sphere_zero_iff_norm.mp (flip i x.val).property,inv_one,one_smul]

theorem flip_push {k : ℕ} (z : Ambient.H (k+1) (Sphere n)) :
    Ambient.push (k+1) (flip i) z = -z := (exchange i).negate (homotopy i) z


def antipodal : C(Sphere 4,Sphere 4) := ⟨fun x => -x,continuous_id.neg⟩

theorem antipodal_eq :
    antipodal = (flip 0).comp
      ((flip 1).comp ((flip 2).comp ((flip 3).comp (flip 4)))) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply PiLp.ext
  intro j
  change (-x).val j = (flip 0 (flip 1 (flip 2 (flip 3 (flip 4 x))))).val j
  rw [coe_neg_sphere,PiLp.neg_apply]
  simp only [flip_apply]
  fin_cases j <;> norm_num

theorem antipodal_push (z : Ambient.H 4 (Sphere 4)) :
    Ambient.push 4 antipodal z = -z := by
  rw [antipodal_eq]
  simp only [Ambient.push_comp,flip_push,neg_neg]

end TwoLink.External.Diag.Reflection
