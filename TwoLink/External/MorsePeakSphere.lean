module

public import TwoLink.External.CurveTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A two-sided circle separates a two-sphere

A map to the unit circle makes one full turn across the tube and is
constant outside. The lift on the complement of the core returns
to zero. A global lift starting at zero on one side instead takes
value two pi on the opposite side, contradicting uniqueness of lifts
if the complement were connected.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open scoped Topology Real
open Function Set Filter

namespace Turn

def angle (t : ℝ) := π * (max (-1) (min t 1) + 1)

def cut (t : ℝ) := if t < 0 then angle t else angle t-2*π

lemma left {t : ℝ} (h : t ≤ -1) : angle t = 0 := by
  simp [angle,max_eq_left ((min_le_left _ _).trans h)]

lemma right {t : ℝ} (h : 1 ≤ t) : angle t = 2*π := by
  rw [angle,min_eq_right h,max_eq_right (by norm_num)]
  ring

lemma low {t : ℝ} (h : t ≤ -1) : cut t = 0 := by
  rw [cut,ite_eq_left (by linarith),left h]

lemma high {t : ℝ} (h : 1 ≤ t) : cut t = 0 := by
  rw [cut,ite_eq_right (by linarith),right h,sub_self]

lemma exp_cut (t : ℝ) : Circle.exp (cut t) = Circle.exp (angle t) := by
  unfold cut
  split
  · rfl
  exact Circle.exp_sub_two_pi _

lemma continuous_angle : Continuous angle := by unfold angle; fun_prop

lemma continuous_cut {t : ℝ} (ht : t ≠ 0) : ContinuousAt cut t := by
  rcases lt_or_gt_of_ne ht with hl | hu
  · apply continuous_angle.continuousAt.congr
    filter_upwards [gt_mem_nhds hl] with s hs using (ite_eq_left hs).symm
  apply (continuous_angle.continuousAt.sub (continuousAt_const (y := 2*π))).congr
  filter_upwards [lt_mem_nhds hu] with s hs using (ite_eq_right (le_of_lt hs).not_gt).symm

end Turn

open Turn

variable {X : Type} [TopologicalSpace X] [T2Space X] (T : Tube X)

open Classical in
def cutLift (x : X) : ℝ := if x ∈ range T.map then cut (T.scalar x) else 0

omit [T2Space X] in
lemma cutLift_map (a : Sphere 1) (t : ℝ) : T.cutLift (T.map (a,t)) = cut t := by
  rw [cutLift,ite_eq_left (mem_range_self _),scalar_map]

lemma cutLift_far {x : X} (hx : x ∉ range T.map) : ∀ᶠ y in 𝓝 x, T.cutLift y = 0 := by
  let K := T.map '' (univ ×ˢ Icc (-1) 1)
  have hk : IsCompact K := (isCompact_univ.prod isCompact_Icc).image T.emb.continuous
  have hn : x ∉ K := fun h => hx (image_subset_range _ _ h)
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with y hy
  by_cases hr : y ∈ range T.map
  · obtain ⟨⟨a,t⟩,rfl⟩ := hr
    rw [cutLift_map]
    have h : t ∉ Icc (-1) 1 := fun h => hy ⟨(a,t),⟨mem_univ _,h⟩,rfl⟩
    rcases lt_or_ge t (-1) with hl|hl
    · exact low hl.le
    exact high (le_of_not_ge fun hu => h ⟨hl,hu⟩)
  rw [cutLift,ite_eq_right hr]

lemma cutLift_continuous : ContinuousOn T.cutLift T.traceᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hr : x ∈ range T.map
  · have hn := mt (T.scalar_zero hr).mp hx
    apply ((continuous_cut hn).comp (T.scalar_continuous hr)).congr
    filter_upwards [T.emb.isOpen_range.mem_nhds hr] with y hy using (ite_eq_left hy).symm
  exact (continuousAt_const (y := (0:ℝ))).congr ((T.cutLift_far hr).mono fun _ h => h.symm)

lemma continuous_turn : Continuous (Circle.exp ∘ T.cutLift) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hr : x ∈ range T.map
  · apply ((Circle.exp.continuous.comp continuous_angle).continuousAt.comp
      (T.scalar_continuous hr)).congr
    filter_upwards [T.emb.isOpen_range.mem_nhds hr] with y hy
    rw [comp_apply,comp_apply,comp_apply,cutLift,ite_eq_left hy,exp_cut]
  exact Circle.exp.continuous.continuousAt.comp ((continuousAt_const (y := (0:ℝ))).congr
    ((T.cutLift_far hr).mono fun _ h => h.symm))


theorem separates_sphere (D : Sphere 2 ≃ₜ X) : ¬IsPreconnected T.traceᶜ := by
  intro hc
  let _ := simplyConnected_sphere (n := 2) le_rfl
  let _ := ChartedSpace.locallyPathConnectedSpace (E 2) (Sphere 2)
  let _ := connected_circle
  obtain ⟨a⟩ := (inferInstance : Nonempty (Sphere 1))
  let j (t : ℝ) := T.map (a,t)
  have hj : Continuous j := T.emb.continuous.comp (continuous_const.prodMk continuous_id)
  have hn (t : ℝ) (ht : t ≠ 0) : j t ∈ T.traceᶜ := mt T.map_trace_iff.mp ht
  have he (t : ℝ) : T.cutLift (j t) = cut t := T.cutLift_map a t
  let f : C(Sphere 2,Circle) := ⟨(Circle.exp ∘ T.cutLift) ∘ D,T.continuous_turn.comp D.continuous⟩
  have h₀ : Circle.exp 0 = f (D.symm (j (-1))) := by
    change _ = Circle.exp (T.cutLift (D (D.symm _)))
    rw [D.apply_symm_apply,he,low le_rfl]
  obtain ⟨l,⟨hl,hf⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (D.symm (j (-1))) 0 h₀
  let g : X → ℝ := l ∘ D.symm
  have hg : Continuous g := l.continuous.comp D.symm.continuous
  have h (z : X) : Circle.exp (g z) = Circle.exp (T.cutLift z) := by
    have h' := congrFun hf (D.symm z)
    change Circle.exp (g z) = Circle.exp (T.cutLift (D (D.symm z))) at h'
    rwa [D.apply_symm_apply] at h'
  have hs : EqOn g T.cutLift T.traceᶜ :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hc hg.continuousOn T.cutLift_continuous
      (fun z _ => h z) (hn (-1) (by norm_num)) (by rw [he,low le_rfl];exact hl)
  have hu : g ∘ j = angle :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (hg.comp hj) continuous_angle
      (funext fun t => (h (j t)).trans (by rw [he,exp_cut];rfl)) (-1)
      (by rw [left le_rfl];exact hl)
  have h₁ := hs (hn 1 one_ne_zero)
  have h₂ : g (j 1) = angle 1 := congrFun hu 1
  rw [he,high le_rfl] at h₁
  rw [right le_rfl] at h₂
  linarith [Real.pi_pos]

end TwoLink.External.Curve.Tube
