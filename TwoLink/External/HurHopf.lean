module

public import TwoLink.External.HurBar
public import TwoLink.External.Hurewicz
public import TwoLink.External.SphereTriangle

/-!
# The kernel of the degree-two Hopf homomorphism

The singular cycle of a collapsed triangle factors through the sphere.
First use this particular sphere class in the kernel theorem. Applying
the same argument to the two-sphere shows its class generates integral
homology whenever an orientation is supplied. This also removes any
sign convention from the result.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular

variable {Y P : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [Group P] {y : Y}
variable (E : FundamentalGroup Y y ≃* P)

def pole : Sphere 2 := sphereTriangle_const.choose

theorem pole_collapsed : Collapsed pole sphereTriangle :=
  collapsed_iff.mpr sphereTriangle_const.choose_spec

def sphereClass : Ambient.H₂ (Sphere 2) := classOf 1 (triangleCycle pole_collapsed)

omit [PathConnectedSpace Y] in
/-- The concrete cycle of a collapsed triangle is a pushforward. -/
theorem triangle_push {σ : Simplex 2 Y} (h : Collapsed y σ) :
    ∃ g : C(Sphere 2,Y), Ambient.push 2 g sphereClass = classOf 1 (triangleCycle h) := by
  obtain ⟨g,hg⟩ := sphereTriangle_descend y σ (collapsed_iff.mp h)
  have hy : g pole = y := by
    let x : Delta 2 := incl 0 (.single 0)
    have hx : ∃ i, x.weights i = 0 := ⟨0,incl_zero 0 _⟩
    rw [← collapsed_iff.mp pole_collapsed x hx]
    exact (DFunLike.congr_fun hg x).trans (collapsed_iff.mp h x hx)
  refine ⟨g,?_⟩
  rw [sphereClass,push_classOf]
  apply congrArg (classOf 1)
  apply Subtype.ext
  rw [pushCycles_val]
  change push 2 g (single sphereTriangle - single (ContinuousMap.const _ pole)) =
    single σ - single (ContinuousMap.const _ y)
  rw [map_sub,push_single,push_single,hg,← hy]
  rfl

theorem kernel_sphere (z : Ambient.H₂ Y) (hz : hopf E z = 0) :
    ∃ g : C(Sphere 2,Y), Ambient.push 2 g sphereClass = z := by
  obtain ⟨x,rfl⟩ := classOf_surjective 1 z
  rw [hopf_class] at hz
  obtain ⟨σ,h,w,hw⟩ := kernel_cycle E x hz
  obtain ⟨g,hg⟩ := triangle_push h
  refine ⟨g,hg.trans (class_eq_iff _ _ |>.mpr ?_).symm⟩
  exact ⟨w,by rw [hw,add_sub_cancel_left]⟩

/-- For a trivial fundamental group the bar projection of every cycle
is zero already on chains. -/
theorem hopf_trivial [Subsingleton P] (z : Ambient.H₂ Y) : hopf E z = 0 := by
  obtain ⟨x,rfl⟩ := classOf_surjective 1 z
  rw [hopf_class,project_zero_iff]
  let c : TwoLink.Algebra.Bar.C₂ P := Finsupp.single (1,1) 1
  have h : bar₂ E = (lift (fun _ : Simplex 1 Y => c)).comp (d 1) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,bar₂,lift_single,d_triangle,map_add,map_sub,
      sub_self,zero_add]
    exact congrArg (fun p => Finsupp.single p (1 : ℤ)) (Subsingleton.elim _ _)
  exact ⟨0,by rw [map_zero,h,AddMonoidHom.comp_apply,cycle_d,map_zero]⟩

theorem sphereClass_unit (o : Ambient.Orientation₂) :
    ∃ j : ℤ, o.symm sphereClass * j = 1 := by
  have : SimplyConnectedSpace (Sphere 2) := simplyConnected_sphere (by decide)
  let i := MulEquiv.refl (FundamentalGroup (Sphere 2) pole)
  obtain ⟨g,hg⟩ := kernel_sphere i (o 1) (hopf_trivial i _)
  refine ⟨o.symm (Ambient.push 2 g (o 1)),?_⟩
  have h := congrArg o.symm (congrArg (Ambient.push 2 g)
    (Hurewicz.generator o sphereClass) |>.trans hg)
  rwa [map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id,AddEquiv.symm_apply_apply] at h

/-- The full kernel assertion, with any identification of the fundamental
group, any choice of orientation and no hypothesis on group homology. -/
theorem hopfKernel : Ambient.HopfKernel := by
  intro Y _ _ y P _ e o
  obtain ⟨j,hj⟩ := sphereClass_unit o
  have hjj : j * j = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hj with h | h <;> simp [h.2]
  refine ⟨hopf e,fun z hz => ?_⟩
  obtain ⟨g,hg⟩ := kernel_sphere e (j • z) (by rw [map_zsmul,hz,zsmul_zero])
  refine ⟨g,?_⟩
  rw [← Hurewicz.generator o sphereClass,map_zsmul] at hg
  calc
    Ambient.push 2 g (o 1) = j • (o.symm sphereClass • Ambient.push 2 g (o 1)) := by
      rw [smul_smul,mul_comm,hj,one_smul]
    _ = z := by rw [hg,smul_smul,hjj,one_smul]

end TwoLink.External.Hur
