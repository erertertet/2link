module

public import TwoLink.External.MorseFlow
public import TwoLink.External.RelativeSmooth

/-!
# Splitting the time parameter of a height translation

Freeze the main translation near either end of the time interval.
The remaining small shift can be prescribed in a collar of that end.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

structure Schedule (u r : ℝ) where
  main : ℝ → ℝ
  smooth : ContDiff ℝ ∞ main
  range : MapsTo main (Icc 0 u) (Icc 0 u)
  small : ∀ t ∈ Icc 0 u, |t-main t| < r
  low : ∀ᶠ t in 𝓝 0, main t = 0
  high : ∀ᶠ t in 𝓝 u, main t = u

theorem schedule {u r : ℝ} (hu : 0 < u) (hr : 0 < r) : Nonempty (Schedule u r) := by
  let d := min (u/3) r
  have hd : 0 < d := lt_min (by linarith) hr
  have hd' : d ≤ u/3 := min_le_left _ _
  have hd'' : d ≤ r := min_le_right _ _
  obtain ⟨K,b,_,hK,hb,h₀,hk,hb'⟩ := RelativeSmooth.cutoff
    (isCompact_singleton (x := (0:ℝ))) (isOpen_Iio (a := d)) (singleton_subset_iff.mpr hd)
  obtain ⟨L,c,_,hL,hc,h₁,hl,hc'⟩ := RelativeSmooth.cutoff
    (isCompact_singleton (x := u)) (isOpen_Ioi (a := u-d))
      (singleton_subset_iff.mpr (show u-d < u by linarith))
  let w (t : ℝ) := (1-b t)*t + c t*(u-t)
  have hz (t : ℝ) (ht : d ≤ t) : b t = 0 := hk _ fun h => ht.not_gt (hK h)
  have ho (t : ℝ) (ht : t ≤ u-d) : c t = 0 := hl _ fun h => ht.not_gt (hL h)
  have hs (t : ℝ) (ht : t ∈ Icc 0 u) : w t ∈ Icc 0 u ∧ |t-w t| < r := by
    have h := ht.1
    have h' := ht.2
    by_cases he : t < d
    · have h₁ : w t = (1-b t)*t := by simp [w,ho t (by linarith)]
      have h₂ := mul_nonneg (hb' t).1 h
      have h₃ := mul_nonneg (sub_nonneg.mpr (hb' t).2) h
      rw [h₁,abs_lt]
      constructor <;> constructor <;> nlinarith
    by_cases he' : u-d < t
    · have h₁ : w t = t + c t*(u-t) := by simp [w,hz t (le_of_not_gt he)]
      have h₂ := mul_nonneg (hc' t).1 (sub_nonneg.mpr h')
      have h₃ := mul_nonneg (sub_nonneg.mpr (hc' t).2) (sub_nonneg.mpr h')
      rw [h₁,abs_lt]
      constructor <;> constructor <;> nlinarith
    simp [w,hz t (le_of_not_gt he),ho t (le_of_not_gt he'),ht,hr]
  refine ⟨⟨w,((contDiff_const.sub hb).mul contDiff_id).add
    (hc.mul (contDiff_const.sub contDiff_id)),fun _ h => (hs _ h).1,fun _ h => (hs _ h).2,?_,?_⟩⟩
  · filter_upwards [mem_interior_iff_mem_nhds.mp (h₀ rfl),
      gt_mem_nhds (show (0:ℝ) < u-d by linarith)] with t ht ht'
    simp [w,show b t = 1 from ht,ho t ht'.le]
  filter_upwards [mem_interior_iff_mem_nhds.mp (h₁ rfl),
    lt_mem_nhds (show d < u by linarith)] with t ht ht'
  simp [w,show c t = 1 from ht,hz t ht'.le]

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {G B H K : X × ℝ → X} {q : X × ℝ} {f : X → ℝ} {d : ℝ} {u v : ℝ → ℝ}

def seqShift (G H : X × ℝ → X) (u v : ℝ → ℝ) (q : X × ℝ) :=
  H (G (q.1,u q.2),v q.2)

lemma Valid.seq (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (he : ∀ t, u t + v t = t)
    (h : Valid n f d G B (q.1,u q.2)) (h' : Valid n f d H K (G (q.1,u q.2),v q.2)) :
    Valid n f d (seqShift G H u v) (seqShift K B v u) q := by
  let a (z : X × ℝ) := (z.1,u z.2)
  let b (z : X × ℝ) := (G (a z),v z.2)
  have ha : ContMDiff (timeModel n) (timeModel n) ∞ a :=
    fun z => contMDiffAt_fst.prodMk (hu.contDiffAt.contMDiffAt.comp z contMDiffAt_snd)
  have hb (z : X × ℝ) (hz : ContMDiffAt (timeModel n) (𝓡 n) ∞ G (a z)) :
      ContMDiffAt (timeModel n) (timeModel n) ∞ b z :=
    (hz.comp z (ha z)).prodMk (hv.contDiffAt.contMDiffAt.comp z contMDiffAt_snd)
  filter_upwards [(ha q).continuousAt.eventually h,
    (hb q h.smooth).continuousAt.eventually h'] with z hz hz'
  refine ⟨hz'.1.comp z (hb z hz.1),?_,?_⟩
  · change f (H (b z)) = _
    rw [hz'.2.1]
    change f (G (a z)) + d * v z.2 = _
    rw [hz.2.1]
    change f z.1 + d * u z.2 + d * v z.2 = _
    rw [add_assoc,← mul_add,he]
  change B (K (H (b z),(b z).2),u z.2) = z.1
  rw [hz'.2.2]
  exact hz.2.2

end TwoLink.External.Morse
