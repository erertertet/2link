module

public import TwoLink.External.SpinRotation
public import TwoLink.External.RelativeSmooth

/-!
# Homotopy invariance of the extension condition

A disk of frames contracts the boundary loop. Conversely, turn a
continuous contraction into a disk which is smooth near the boundary.
Relative approximation keeps those boundary values exactly and remains
in the open set of invertible matrices.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Metric Manifold FrameTube
open scoped ContDiff Manifold Topology unitInterval

abbrev Frames (A F : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := {L : A →L[ℝ] F // L.IsInvertible}

variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Sphere 1 → A →L[ℝ] F}

def loop (ha : Continuous a) (hi : ∀ x, (a x).IsInvertible) : C(Sphere 1,Frames A F) :=
  ⟨fun x => ⟨a x,hi x⟩,ha.subtype_mk _⟩

def Bounds (g : C(Sphere 1,Frames A F)) := ∃ L : Frames A F, g.Homotopic (.const _ L)

theorem Extends.bounds {g : C(Sphere 1,Frames A F)} (h : Extends (fun x => (g x).val)) :
    Bounds g := by
  obtain ⟨B,hB,hBi,he⟩ := h
  refine ⟨⟨B 0,hBi 0⟩,⟨⟨⟨fun z : I × Sphere 1 =>
    ⟨B ((1-z.1.val) • z.2.val),hBi _⟩,?_⟩,?_,?_⟩⟩⟩
  · exact (hB.continuous.comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  · intro x
    apply Subtype.ext
    change B ((1-(0:I).val) • x.val) = _
    rw [show (0:I).val = 0 from rfl,sub_zero,one_smul,he]
  · intro x
    apply Subtype.ext
    change B ((1-(1:I).val) • x.val) = B 0
    rw [show (1:I).val = 1 from rfl,sub_self,zero_smul]

def contract : ContDiffBump (0:E 2) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def clock (z : E 2) : I := ⟨contract z,contract.nonneg,contract.le_one⟩

lemma clock_cont : Continuous clock := contract.continuous.subtype_mk _

lemma clock_zero {z : E 2} (hz : 1/2 ≤ ‖z‖) : clock z = 0 :=
  Subtype.ext (contract.zero_of_le_dist (by simpa [contract] using hz))

lemma clock_one {z : E 2} (hz : z ∈ closedBall 0 contract.rIn) : clock z = 1 :=
  Subtype.ext (contract.one_of_mem_closedBall hz)

variable [FiniteDimensional ℝ A]

theorem Bounds.extends {g : C(Sphere 1,Frames A F)} (h : Bounds g)
    (hs : Smooth (fun x => (g x).val)) : Extends (fun x => (g x).val) := by
  obtain ⟨L,⟨H⟩⟩ := h
  let f := fun z : E 2 => (H (clock z,angle z)).val
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      apply (continuousAt_const (y := L.val)).congr_of_eventuallyEq
      filter_upwards [closedBall_mem_nhds (0:E 2) contract.rIn_pos] with z hz
      simp only [f,clock_one hz,H.apply_one,ContinuousMap.const_apply]
    · exact continuous_subtypeVal.continuousAt.comp (H.continuous.continuousAt.comp
        (clock_cont.continuousAt.prodMk (angle_smooth hz).continuousAt))
  have he (z) (hz : 1/2 ≤ ‖z‖) : f z = (g (angle z)).val := by
    simp only [f,clock_zero hz,H.apply_zero]
  let W := {z : E 2 | 1/2 < ‖z‖}
  have hw : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hs' : ContDiffOn ℝ ∞ f W := by
    intro z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hz)
    have hd := contMDiffAt_iff_contDiffAt.mp ((hs _).comp z (angle_smooth hn))
    exact (hd.congr_of_eventuallyEq ((hw.eventually_mem hz).mono
      fun _ h => he _ (le_of_lt h))).contDiffWithinAt
  let S := range (fun z => (H z).val)
  have hS : IsCompact S := isCompact_range (continuous_subtypeVal.comp H.continuous)
  have ho : IsOpen {B : A →L[ℝ] F | B.IsInvertible} :=
    isOpen_iff_mem_nhds.mpr fun _ hi => ContinuousLinearMap.IsInvertible.eventually_nhds hi
  obtain ⟨ε,hε,hb⟩ := hS.exists_thickening_subset_open ho (by
    rintro _ ⟨z,rfl⟩; exact (H z).property)
  have hu : (closedBall (0:E 2) 1) ⊆ ball (0:E 2) 1 ∪ W := by
    intro z _
    rw [mem_union,mem_ball,dist_zero_right]
    change ‖z‖ < 1 ∨ 1/2 < ‖z‖
    by_cases h : ‖z‖ < 1
    · exact Or.inl h
    · exact Or.inr (by linarith)
  obtain ⟨B,C,U,_,hC,heq,_,ha,hU,hK,_,hB⟩ := RelativeSmooth.smooth isOpen_univ
    hc.continuousOn isOpen_ball (subset_univ _) hw hs' (isCompact_closedBall _ _) hu hε
  refine ⟨B,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ closedBall (0:E 2) 1
    · exact hB.contDiffAt (hU.mem_nhds (hK hz))
    have hm : z ∈ W := (by
      rw [mem_closedBall,dist_zero_right,not_le] at hz
      exact lt_trans (by norm_num : (1:ℝ)/2 < 1) hz)
    apply (hs'.contDiffAt (hw.mem_nhds hm)).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    exact heq (fun h => hy (ball_subset_closedBall (hC h)))
  · intro z
    exact hb (mem_thickening_iff.mpr ⟨f z,mem_range_self (clock z,angle z),
      by rw [dist_eq_norm]; exact ha z⟩)
  · intro x
    have hz : x.val ∉ C := fun h => by
      have ht := hC h
      simp at ht
    rw [heq (show x.val ∈ Cᶜ from hz),he x.val (by simp; norm_num)]
    simp

lemma bounds_iff {g : C(Sphere 1,Frames A F)} (hs : Smooth (fun x => (g x).val)) :
    Extends (fun x => (g x).val) ↔ Bounds g := ⟨Extends.bounds,fun h => h.extends hs⟩

theorem homotopy {g h : C(Sphere 1,Frames A F)}
    (hg : Smooth (fun x => (g x).val)) (hh : Smooth (fun x => (h x).val))
    (he : g.Homotopic h) : Extends (fun x => (g x).val) ↔ Extends (fun x => (h x).val) := by
  rw [bounds_iff hg,bounds_iff hh]
  exact ⟨fun ⟨L,hL⟩ => ⟨L,he.symm.trans hL⟩,fun ⟨L,hL⟩ => ⟨L,he.trans hL⟩⟩

theorem homotopy_of_continuous {b : Sphere 1 → A →L[ℝ] F}
    (ha : Smooth a) (hb : Smooth b) {H : I × Sphere 1 → A →L[ℝ] F}
    (hc : Continuous H) (hi : ∀ z, (H z).IsInvertible)
    (h0 : ∀ x, H (0,x) = a x) (h1 : ∀ x, H (1,x) = b x) :
    Extends a ↔ Extends b := by
  have hai (x) : (a x).IsInvertible := by rw [← h0]; exact hi _
  have hbi (x) : (b x).IsInvertible := by rw [← h1]; exact hi _
  apply homotopy (g := loop ha.continuous hai) (h := loop hb.continuous hbi) ha hb
  exact ⟨⟨⟨_,hc.subtype_mk hi⟩,fun x => Subtype.ext (h0 x),fun x => Subtype.ext (h1 x)⟩⟩

end TwoLink.External.Spin
