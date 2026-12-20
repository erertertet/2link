module

public import TwoLink.External.MorseRimHeight
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth defining function with the prescribed boundary germ
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open scoped ContDiff Topology Manifold Classical
open Function Set Filter Metric Manifold

attribute [local instance] hausdorff manifold countable

structure Seed (B : FibreBody) where
  f : B.X → ℝ
  smooth : Morse.Smooth 3 f
  bound : ∀ x, 1/2 ≤ f x
  inner : ∀ x ∈ interior B.K, f x < 1
  outer : ∀ x ∉ B.K, 1 < f x
  rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, f (B.c (x,t)) = 1-t

variable {B : FibreBody}

def defaultValue (B : FibreBody) (x : B.X) : ℝ := if x ∈ B.K then 1/2 else 2

lemma default_constant {x : B.X} (hx : x ∉ frontier B.K) :
    ∀ᶠ y in 𝓝 x, B.defaultValue y = B.defaultValue x := by
  by_cases hu : x ∈ B.K
  · have hi : x ∈ interior B.K := by
      by_contra hn
      exact hx ⟨subset_closure hu,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    simp [defaultValue,hu,hy]
  filter_upwards [B.compact.isClosed.isOpen_compl.mem_nhds hu] with y hy
  simp [defaultValue,hu,show y ∉ B.K from hy]

lemma uniform_rim {P : B.X → Prop}
    (h : ∀ x ∈ frontier B.K, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, P (B.c (x,t)) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set (Sphere 2)), P (B.c (x,t)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (continuous_swap.continuousAt (x := ((0:ℝ),x))).eventually
      ((B.smooth x).self_of_nhds.continuousAt.eventually (h _ (B.rim_frontier x)))
  exact hh.mono fun _ ht x => ht x (mem_univ _)

namespace Collar

variable (C : B.Collar)

def narrow : Set B.X := C.target ∩ {x | |C.time x| < 1/4}

lemma narrow_open : IsOpen C.narrow := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,h⟩
  exact inter_mem (C.open_target.mem_nhds hx)
    ((C.time_smooth hx).continuousAt.abs.eventually (gt_mem_nhds h))

lemma narrow_covers : frontier B.K ⊆ C.narrow := by
  intro x hx
  have ht := C.covers hx
  exact ⟨ht,show |C.time x| < 1/4 by rw [(C.boundary ht).mp hx];norm_num⟩

def blend (b : B.X → ℝ) (x : B.X) : ℝ :=
  b x * (1-C.time x) + (1-b x) * B.defaultValue x

variable {b : B.X → ℝ}

lemma blend_smooth (hb : Morse.Smooth 3 b)
    (h₀ : ∀ x ∉ C.narrow, ∀ᶠ y in 𝓝 x, b y = 0)
    (h₁ : ∀ x ∈ frontier B.K, ∀ᶠ y in 𝓝 x, b y = 1) :
    Morse.Smooth 3 (C.blend b) := by
  intro x
  by_cases hx : x ∈ frontier B.K
  · have hd : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
    apply (hd.contMDiff.contMDiffAt.comp x (C.time_smooth (C.covers hx))).congr_of_eventuallyEq
    filter_upwards [h₁ x hx] with y hy
    simp [blend,hy]
  by_cases hu : x ∈ C.narrow
  · let g (z : ℝ × ℝ) := z.1 * (1-z.2) + (1-z.1) * B.defaultValue x
    have hd : ContDiff ℝ ∞ g := by unfold g; fun_prop
    apply (hd.contMDiff.contMDiffAt.comp x ((hb x).prodMk_space
      (C.time_smooth hu.1))).congr_of_eventuallyEq
    filter_upwards [default_constant hx] with y hy
    simp [blend,hy,g]
  apply (contMDiffAt_const (c := B.defaultValue x)).congr_of_eventuallyEq
  filter_upwards [default_constant hx,h₀ x hu] with y hy hy'
  simp [blend,hy,hy']

include C in
theorem seed : Nonempty B.Seed := by
  have : LocallyCompactSpace B.X := ChartedSpace.locallyCompactSpace (E 3) B.X
  have hd : Disjoint C.narrowᶜ (frontier B.K) :=
    disjoint_left.mpr fun _ hx hy => hx (C.narrow_covers hy)
  obtain ⟨b,h₀,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := ⊤) C.narrow_open.isClosed_compl isClosed_frontier hd
  have hz (x : B.X) (hx : x ∉ C.narrow) : ∀ᶠ y in 𝓝 x, b y = 0 :=
    h₀.filter_mono (nhds_le_nhdsSet hx)
  have ho (x : B.X) (hx : x ∈ frontier B.K) : ∀ᶠ y in 𝓝 x, b y = 1 :=
    h₁.filter_mono (nhds_le_nhdsSet hx)
  have out (x : B.X) (hx : x ∉ C.narrow) : C.blend b x = B.defaultValue x := by
    simp [blend,(hz _ hx).self_of_nhds]
  refine ⟨⟨C.blend b,C.blend_smooth b.contMDiff hz ho,?_,?_,?_,?_⟩⟩
  · intro x
    have hv : 1/2 ≤ B.defaultValue x := by unfold defaultValue;split <;> norm_num
    by_cases hx : x ∈ C.narrow
    · have ht : C.time x < 1/4 := (abs_lt.mp hx.2).2
      unfold blend
      nlinarith [(hb x).1,(hb x).2]
    rw [out x hx]
    exact hv
  · intro x hx
    have hm := interior_subset hx
    by_cases hu : x ∈ C.narrow
    · have ht := (C.mem hu.1).mp hm
      have hp : 0 < C.time x := lt_of_le_of_ne ht fun he =>
        ((C.boundary hu.1).mpr he.symm).2 hx
      rw [blend,defaultValue,ite_eq_left hm]
      rcases (hb x).1.eq_or_lt with he | hp'
      · rw [← he]; norm_num
      linarith [mul_pos hp' hp,(hb x).2]
    rw [out x hu,defaultValue,ite_eq_left hm]
    norm_num
  · intro x hx
    by_cases hu : x ∈ C.narrow
    · have hp : C.time x < 0 := lt_of_not_ge fun ht => hx ((C.mem hu.1).mpr ht)
      rw [blend,defaultValue,ite_eq_right hx]
      rcases (hb x).1.eq_or_lt with he | hp'
      · rw [← he]; norm_num
      linarith [mul_neg_of_pos_of_neg hp' hp,(hb x).2]
    rw [out x hu,defaultValue,ite_eq_right hx]
    norm_num
  filter_upwards [uniform_rim ho,C.near] with t ht hv x
  simp [blend,ht,hv]

end Collar
end TwoLink.External.FibreBody
