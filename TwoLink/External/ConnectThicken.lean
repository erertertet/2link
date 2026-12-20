module

public import TwoLink.External.ConnectMarker

/-!
# Extending the relative homotopy across the transverse disks

Shrink the transverse disks to their axes in the middle, leaving
the two collars alone. Perform the axial homotopy there, then
expand back using the new marking.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology unitInterval
open Set Function Metric Filter Trace.Ends

abbrev Strip (r : ℝ) := ↥middle × ↥(ball (0 : E 3 × ℝ) r)

def rim (r : ℝ) : Set (Strip r) := {x | 6/7 ≤ |x.1.val|}

def scale (t : ℝ) := min 1 (max 0 (42 * (|t| - 5/6)))

lemma scale_bounds (t : ℝ) : scale t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma scale_small {t : ℝ} (ht : |t| ≤ 5/6) : scale t = 0 := by
  rw [scale,max_eq_left (by linarith : 42 * (|t| - 5/6) ≤ 0),min_eq_right zero_le_one]

lemma scale_large {t : ℝ} (ht : 6/7 ≤ |t|) : scale t = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

variable {r : ℝ} {Y : Type} [TopologicalSpace Y]

def factor (z : I × Strip r) := 1 - z.1.val * (1 - scale z.2.1.val)

lemma factor_bounds (z : I × Strip r) : factor z ∈ Icc (0:ℝ) 1 := by
  have h := scale_bounds z.2.1.val
  unfold factor
  constructor <;> nlinarith [h.1,h.2,z.1.property.1,z.1.property.2]

lemma scale_mem (z : I × Strip r) : factor z • z.2.2.val ∈ ball 0 r := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (factor_bounds z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (factor_bounds z).2).trans_lt
    (mem_ball_zero_iff.mp z.2.2.property)

def shrink (r : ℝ) : C(I × Strip r, Strip r) :=
  ⟨fun z => (z.2.1,⟨_,scale_mem z⟩),continuous_snd.fst.prodMk
    (((show Continuous (factor (r := r)) by unfold factor scale;fun_prop).smul
      continuous_snd.snd.subtypeVal).subtype_mk _)⟩

def snap (r : ℝ) : C(Strip r,Strip r) :=
  ⟨fun x => shrink r (1,x),(shrink r).continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma shrink_rim (s : I) {x : Strip r} (hx : x ∈ rim r) : shrink r (s,x) = x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change factor (s,x) • x.2.val = x.2.val
  have ht : 6/7 ≤ |x.1.val| := hx
  simp [factor,scale_large ht]

lemma homotopic_snap (f : C(Strip r,Y)) : f.HomotopicRel (f.comp (snap r)) (rim r) := by
  refine ⟨⟨⟨f.comp (shrink r),?_,fun x => rfl⟩,?_⟩⟩
  · intro x
    apply congrArg f
    refine Prod.ext rfl (Subtype.ext ?_)
    change factor (0,x) • x.2.val = x.2.val
    simp [factor]
  intro s x hx
  exact congrArg f (shrink_rim s hx)

def axis (hr : 0 < r) : C(middle,Strip r) :=
  ⟨fun t => (t,⟨0,mem_ball_self hr⟩),continuous_id.prodMk continuous_const⟩

lemma snap_axis (hr : 0 < r) (x : Strip r) (hx : |x.1.val| ≤ 5/6) :
    snap r x = axis hr x.1 := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change factor (1,x) • x.2.val = 0
  simp [factor,scale_small hx]

theorem thicken (hr : 0 < r) {f g : C(Strip r,Y)}
    (hn : (f.comp (axis hr)).HomotopicRel (g.comp (axis hr)) edge)
    (he : ∀ x : Strip r, 5/6 ≤ |x.1.val| → f x = g x) :
    f.HomotopicRel g (rim r) := by
  obtain ⟨H⟩ := hn
  let F (z : I × Strip r) :=
    if |z.2.1.val| ≤ 5/6 then H (z.1,z.2.1) else g (snap r z.2)
  have hc : Continuous F := by
    apply continuous_if_le continuous_snd.fst.subtypeVal.abs continuous_const
      (H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn
      (g.continuous.comp ((snap r).continuous.comp continuous_snd)).continuousOn
    rintro ⟨s,x⟩ hx
    change |x.1.val| = 5/6 at hx
    change H (s,x.1) = g (snap r x)
    rw [snap_axis hr x hx.le]
    exact H.eq_snd s (show x.1 ∈ edge from by change 3/4 ≤ |x.1.val|;linarith)
  refine (homotopic_snap f).trans (ContinuousMap.HomotopicRel.trans ?_ (homotopic_snap g).symm)
  refine ⟨⟨⟨⟨F,hc⟩,?_,?_⟩,?_⟩⟩
  · intro x
    change F (0,x) = f (snap r x)
    unfold F
    split
    · rename_i hx
      rw [snap_axis hr x hx]
      exact H.map_zero_left x.1
    rename_i hx
    exact (he (snap r x) (le_of_not_ge hx)).symm
  · intro x
    change F (1,x) = g (snap r x)
    unfold F
    split
    · rename_i hx
      rw [snap_axis hr x hx]
      exact H.map_one_left x.1
    rfl
  intro s x hx
  change 6/7 ≤ |x.1.val| at hx
  change F (s,x) = f (snap r x)
  have ht : 5/6 < |x.1.val| := by linarith
  exact (ite_eq_right ht.not_ge).trans (he (snap r x) ht.le).symm

end TwoLink.External.Meridian.Connect
