module

public import TwoLink.External.SpinProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The extension classes for continuous loops

Approximate continuously varying frames in a small uniform neighborhood,
using a straight line homotopy through invertible maps. This transfers
the composition formula to loops with corners or arbitrary continuous
parametrizations.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Metric Manifold FrameTube
open scoped ContDiff Manifold Topology unitInterval

variable {A D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Bounds.congr {f g : C(Sphere 1,Frames A F)} (h : f.Homotopic g) :
    Bounds f ↔ Bounds g :=
  ⟨fun ⟨L,hL⟩ => ⟨L,h.symm.trans hL⟩,fun ⟨L,hL⟩ => ⟨L,h.trans hL⟩⟩

theorem approximate [FiniteDimensional ℝ A] (f : C(Sphere 1,Frames A F)) :
    ∃ g : C(Sphere 1,Frames A F), Smooth (fun x => (g x).val) ∧ f.Homotopic g := by
  let a := fun x => (f x).val
  have ha : Continuous a := continuous_subtypeVal.comp f.continuous
  have ho : IsOpen {B : A →L[ℝ] F | B.IsInvertible} :=
    isOpen_iff_mem_nhds.mpr fun _ hi => ContinuousLinearMap.IsInvertible.eventually_nhds hi
  obtain ⟨ε,hε,hb⟩ := (isCompact_range ha).exists_thickening_subset_open ho (by
    rintro _ ⟨x,rfl⟩; exact (f x).property)
  let U (x : Sphere 1) := ball (a x) ε
  have hu (x) : Convex ℝ (U x) := convex_ball _ _
  have hv (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ U y := by
    refine ⟨a x,?_⟩
    filter_upwards [ha.continuousAt.eventually (ball_mem_nhds (a x) hε)] with y hy
    exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)
  have hi (x) (v) (hv : v ∈ U x) : v.IsInvertible :=
    hb (mem_thickening_iff.mpr ⟨a x,mem_range_self x,mem_ball.mp hv⟩)
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (𝓡 1) (n := ⊤) hu hv
  let H (z : I × Sphere 1) := (1-z.1.val) • a z.2 + z.1.val • g z.2
  have hc : Continuous H := by unfold H; fun_prop
  have he (z) : (H z).IsInvertible := hi z.2 _ (hu _ (mem_ball_self hε) (hg z.2)
    (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _))
  refine ⟨loop g.contMDiff.continuous (fun x => hi _ _ (hg x)),g.contMDiff,
    ⟨⟨⟨_,hc.subtype_mk he⟩,?_,?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = a x
    simp [H]
  · intro x
    apply Subtype.ext
    change H (1,x) = g x
    simp [H]

def compose : C(Frames D F × Frames A D,Frames A F) where
  toFun z := ⟨z.1.val.comp z.2.val,z.1.property.comp z.2.property⟩
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_fst).clm_comp
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

def composeLoops (f : C(Sphere 1,Frames D F)) (g : C(Sphere 1,Frames A D)) :
    C(Sphere 1,Frames A F) := compose.comp (f.prodMk g)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]

theorem compose_iff (hd : 3 ≤ Module.finrank ℝ D)
    (f : C(Sphere 1,Frames D F)) (g : C(Sphere 1,Frames A D)) :
    Bounds (composeLoops f g) ↔ (Bounds f ↔ Bounds g) := by
  obtain ⟨f',hf,⟨p⟩⟩ := approximate f
  obtain ⟨g',hg,⟨q⟩⟩ := approximate g
  have h : (composeLoops f g).Homotopic (composeLoops f' g') :=
    ⟨(ContinuousMap.Homotopy.refl compose).comp (p.prodMk q)⟩
  have hs : Smooth (fun x => (composeLoops f' g' x).val) := hf.clm_comp hg
  rw [Bounds.congr h,Bounds.congr (show f.Homotopic f' from ⟨p⟩),
    Bounds.congr (show g.Homotopic g' from ⟨q⟩),← bounds_iff hs,← bounds_iff hf,← bounds_iff hg]
  exact comp_iff hd hf (fun x => (f' x).property) hg (fun x => (g' x).property)

end TwoLink.External.Spin
