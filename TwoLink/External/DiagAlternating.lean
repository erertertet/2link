module

public import TwoLink.External.DiagSlice
public import TwoLink.External.DiagReflection

/-!
# An alternating diagonal cocycle in dimension five

Exchanging coordinates negates the normal vector. The antipodal map on
the link four-sphere acts by minus one on top homology, so averaging a
relative Thom cocycle with the negative of its transpose leaves every
local index unchanged. This gives antisymmetry on all chains.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open Reflection (antipodal antipodal_push)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem swap_off : MapsTo ContinuousMap.prodSwap (off X) (off X) :=
  fun _ h e => h (Eq.symm e)

theorem swap_bounds {z : Chain n (X × X)} (hz : z ∈ bounds n (off X) univ) :
    push n .prodSwap z ∈ bounds n (off X) univ := by
  obtain ⟨_,w,_,hw⟩ := mem_bounds.mp hz
  apply mem_bounds.mpr
  refine ⟨fun _ _ => subset_univ _,push (n+1) .prodSwap w,fun _ _ => subset_univ _,?_⟩
  rw [d_push,← map_sub]
  exact inside_map _ swap_off hw

namespace Chart

variable (c : Chart X)

def swap : C(c.punctured,c.punctured) :=
  ⟨fun z => ⟨z.val.swap,⟨z.property.1.2,z.property.1.1⟩,swap_off z.property.2⟩,
    (ContinuousMap.prodSwap.continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma projection_swap :
    c.projection.toFun.comp c.swap = antipodal.comp c.projection.toFun := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (c.projection.toFun (c.swap z)).val = (-(c.projection.toFun z)).val
  rw [coe_neg_sphere,projection_val,projection_val]
  change ‖c.e (c.base z) - c.e (c.tip z)‖⁻¹ • (c.e (c.base z) - c.e (c.tip z)) = _
  rw [norm_sub_rev,← neg_sub (c.e (c.tip z)) (c.e (c.base z)),smul_neg]

def transpose (z : cycles 5 (off X) c.sq) : cycles 5 (off X) c.sq :=
  ⟨push 5 .prodSwap z.val,cycles_map (U := c.sq) (V := c.sq)
    .prodSwap (fun _ h => ⟨h.2,h.1⟩) swap_off z.property⟩

theorem number_transpose (z : cycles 5 (off X) c.sq) :
    c.number (c.transpose z) = -c.number z := by
  have e : boundaryClass 4 (off X) c.sq (c.transpose z) =
      Ambient.push 4 c.swap (boundaryClass 4 (off X) c.sq z) :=
    boundaryClass_map .prodSwap c.swap (fun _ => rfl) z (c.transpose z).property
  change sphereTop 3 (Ambient.push 4 c.projection.toFun
    (boundaryClass 4 (off X) c.sq (c.transpose z))) =
    -sphereTop 3 (Ambient.push 4 c.projection.toFun (boundaryClass 4 (off X) c.sq z))
  rw [e,← Ambient.push_comp,projection_swap,Ambient.push_comp,antipodal_push,map_neg]

end Chart

def alternating (f : Weight 5 (X × X)) : Weight 5 (X × X) :=
  (1/2 : ℚ) • (f - f.comp (push 5 .prodSwap))

lemma alternating_apply (f : Weight 5 (X × X)) (z : Chain 5 (X × X)) :
    alternating f z = (f z - f (push 5 .prodSwap z)) / 2 := by
  rw [alternating,AddMonoidHom.smul_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply,smul_eq_mul]
  ring

lemma alternating_swap (f : Weight 5 (X × X)) (z : Chain 5 (X × X)) :
    alternating f (push 5 .prodSwap z) = -alternating f z := by
  have he : (ContinuousMap.prodSwap : C(X × X,X × X)).comp .prodSwap = .id (X × X) :=
    ContinuousMap.ext fun _ => rfl
  rw [alternating_apply,alternating_apply,← push_comp,he,push_id]
  ring

theorem IsThom.alternating {f : Weight 5 (X × X)} (hf : IsThom f) :
    IsThom (alternating f) where
  valid := by
    intro z hz
    change Diag.alternating f z = 0
    rw [alternating_apply,show f z = 0 from hf.valid hz,
      show f (push 5 .prodSwap z) = 0 from hf.valid (swap_bounds hz),sub_zero,zero_div]
  local_index c := by
    obtain ⟨s,hs⟩ := hf.local_index c
    refine ⟨s,fun z => ?_⟩
    rw [alternating_apply,hs z]
    change (_ - f (c.transpose z).val) / 2 = _
    rw [hs (c.transpose z),c.number_transpose,Int.cast_neg,smul_neg]
    ring

theorem alternating_thom [T2Space X] [ChartedSpace Model X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] :
    ∃ f : Weight 5 (X × X), IsThom f ∧ ∀ z, f (push 5 .prodSwap z) = -f z := by
  obtain ⟨f,hf⟩ := thom (X := X)
  exact ⟨alternating f,hf.alternating,alternating_swap f⟩

end TwoLink.External.Diag
