module

public import TwoLink.External.MorseCancelMiddle

/-!
# The interpolating product panel is regular
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable {A : Stage f 0 3} {D : Stage f 1 2} {e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space}
  {p : Sphere 0} {z : A.B.Space} {w : E 2} {δ : ℝ}
variable (W : Window (f A.x-A.d) (f A.x+A.d) (f D.x-D.d) (f D.x+D.d)) {t : ℝ}

lemma time_slope {F : A.B.Space × ℝ → ℝ}
    (h : ∃ r ≠ 0, HasDerivAt (fun x => F (z,x)) r t) : MotionSlope A.B F (z,t) := by
  obtain ⟨r,hr,hd⟩ := h
  let l : ℝ → A.B.Space × ℝ := fun s => (z,t+s)
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel 2) ∞ l 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.add contMDiffAt_id)
  have he : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id' _).const_add _
  have hh : HasDerivAt (fun x => F (z,x)) r (t+0) := by simpa using hd
  exact ⟨l,by simp [l],hs,_,mul_ne_zero hr one_ne_zero,hh.comp 0 he⟩

namespace Caps

variable (C : A.Caps D e p δ)
include C

set_option maxHeartbeats 600000 in
lemma middle_horizontal (ht : t ∈ Icc (f A.x+A.d) (f D.x-D.d)) (hz : z ∈ A.home)
    (h : 0 < A.light D e δ z) (hl : A.light D e δ z ≠ 1) :
    MotionSlope A.B (A.middleHeight D e p W δ) (z,t) := by
  have hn : A.disk D e z ≠ 0 := by
    intro hh
    have he := C.near_site hz h
    rw [hh] at he
    exact hl (he ▸ C.center_light)
  obtain ⟨c,hc,hs,⟨s,hs',hd⟩,⟨u,hu,hd'⟩,hv⟩ := C.grow hz h hn
  have hc' : c 0 ∈ A.home := by rwa [hc]
  have h' : 0 < (A.light D e δ ∘ c) 0 := by rwa [comp_apply,hc]
  obtain ⟨j,hj,hdj⟩ := W.bridge_horiz ht h' (A.cosine_mem D e p (c 0))
    (C.weight_bound h') hd' hd hv hu hs' (by
      have := norm_pos_iff.mpr hn
      positivity)
  let l := fun x => (c x,t)
  have hm : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel 2) ∞ l 0 := hs.prodMk contMDiffAt_const
  refine ⟨l,Prod.ext hc rfl,hm,j,hj.ne',hdj.congr_of_eventuallyEq ?_⟩
  exact hm.continuousAt.eventually (A.middle_inside D e p W hc' δ t)

set_option maxHeartbeats 500000 in
lemma middle_slope (z : A.B.Space) (ht : t ∈ Icc (f A.x+A.d) (f D.x-D.d)) :
    MotionSlope A.B (A.middleHeight D e p W δ) (z,t) := by
  have hh := A.light_bound D e δ z
  rcases hh.1.eq_or_lt with h|h
  · apply time_slope
    simp only [A.mid_zero D e p W h.symm]
    by_cases hz : z ∈ A.home
    · simp only [ite_eq_left hz]
      exact ⟨_,(W.profile_pos ⟨W.ua.le.trans ht.1,ht.2⟩).ne',W.profile_deriv⟩
    simp only [ite_eq_right hz]
    exact ⟨1,one_ne_zero,hasDerivAt_id' _⟩
  by_cases hz : z ∈ A.home
  · by_cases hl : A.light D e δ z = 1
    · apply time_slope
      simp only [middleHeight,ite_eq_left hz]
      exact W.bridge_deriv ht (A.cosine_mem D e p _) (C.weight_bound h)
        (.inr ⟨hl,C.near_front hz h⟩)
    exact C.middle_horizontal W ht hz h hl
  apply time_slope
  simp only [middleHeight,ite_eq_right hz]
  obtain ⟨r,hr,hd⟩ := W.outer_deriv ht hh (C.weight_bound h)
  exact ⟨r,hr.ne',hd⟩

theorem middle_panel [T2Space X] :
    ∃ M : ProductPanel A.B (f D.x-D.d) (f A.x-A.d) (f D.x+D.d),
      M.g = A.middleHeight D e p W δ :=
  ⟨⟨_,fun _ ht => C.middle_smooth W _ ht,fun _ ht => C.middle_slope W _ ht,
    fun _ ht => C.middle_range W _ ht⟩,rfl⟩

end Caps
end Stage
end TwoLink.External.Morse
