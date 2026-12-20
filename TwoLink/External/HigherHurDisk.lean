module

public import TwoLink.External.HigherHurSphere
public import TwoLink.External.Hurewicz

/-!
# Extending spherical maps over closed balls

The quotient of the radial cylinder obtained by contracting its inner
end is the closed unit ball. The contraction obtained from Hurewicz
injectivity descends through this quotient with the prescribed boundary.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Metric Topology Ambient
local notation "I" => unitInterval

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev Ball (n : ℕ) := ↥(closedBall (0 : E n) 1)

def rim (v : Sphere n) : Ball (n+1) := ⟨v.val,sphere_subset_closedBall v.property⟩

theorem norm_r (t : I) (v : Sphere n) : ‖t.val • v.val‖ = t.val := by
  have hv : ‖v.val‖ = 1 := by simp
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,hv,mul_one]

def radial {m : ℕ} : C(unitInterval × Sphere m,Ball (m+1)) := by
  let f (p : unitInterval × Sphere m) := p.1.val • p.2.val
  have hf : Continuous f := continuous_fst.subtypeVal.smul continuous_snd.subtypeVal
  have h (p : unitInterval × Sphere m) : f p ∈ closedBall (0 : E (m+1)) 1 := by
    unfold f
    rw [mem_closedBall,dist_zero_right,norm_r]
    exact p.1.property.2
  exact ⟨_,hf.subtype_mk h⟩

theorem radial_quotient : IsQuotientMap (radial (m := n)) := by
  apply radial.continuous.isClosedMap.isQuotientMap radial.continuous
  intro w
  by_cases hw : w.val = 0
  · let v : Sphere n := Classical.choice
      ((NormedSpace.sphere_nonempty (x := (0 : E (n+1))) (r := 1)).mpr zero_le_one).coe_sort
    exact ⟨(0,v),Subtype.ext ((zero_smul ℝ v.val).trans hw.symm)⟩
  let t : I := ⟨‖w.val‖,norm_nonneg _,by
    have h := w.property
    rwa [mem_closedBall,dist_zero_right] at h⟩
  let v : Sphere n := ⟨‖w.val‖⁻¹ • w.val,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  exact ⟨(t,v),Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w.val)⟩

theorem extend (f : C(Sphere n,X)) {x : X} (hf : f.Homotopic (.const _ x)) :
    ∃ g : C(Ball (n+1),X), ∀ v : Sphere n, g (rim v) = f v := by
  obtain ⟨H⟩ := hf.symm
  have h : Function.FactorsThrough H.toContinuousMap radial := by
    rintro ⟨t,u⟩ ⟨s,v⟩ he
    have hs : t.val • u.val = s.val • v.val := congrArg Subtype.val he
    have ht : t = s := Subtype.ext <| (norm_r t u).symm.trans
      ((congrArg norm hs).trans (norm_r s v))
    subst s
    by_cases hz : t.val = 0
    · have ht' : t = 0 := Subtype.ext hz
      subst t
      exact (H.apply_zero u).trans (H.apply_zero v).symm
    · have hv : u = v := Subtype.ext (by
        rw [← inv_smul_smul₀ hz u.val,hs,inv_smul_smul₀ hz v.val])
      rw [hv]
  let g := radial_quotient.lift H.toContinuousMap h
  refine ⟨g,fun v => ?_⟩
  have he : radial (1,v) = rim v := Subtype.ext (one_smul ℝ v.val)
  rw [← he]
  exact (DFunLike.congr_fun (radial_quotient.lift_comp H.toContinuousMap h) (1,v)).trans
    (H.apply_one v)

theorem extend_four [SimplyConnectedSpace X] [Subsingleton (H₂ X)]
    [Subsingleton (H 3 X)] [Subsingleton (H 4 X)] (f : C(Sphere 4,X)) :
    ∃ g : C(Ball 5,X), ∀ v : Sphere 4, g (rim v) = f v :=
  extend f (null_four f (Classical.choice (inferInstance : Nonempty X)))

theorem hurewiczTwo : HurewiczTwo := by
  intro Y _ _ o f hf
  refine ⟨f trianglePole,(based_null trianglePole f ?_ ?_).homotopic⟩
  · intro k hk
    omega
  · rw [← Hurewicz.generator o (model trianglePole).cls,map_zsmul,hf,zsmul_zero]

end TwoLink.External.HigherHur
