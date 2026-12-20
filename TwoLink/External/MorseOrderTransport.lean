module

public import TwoLink.External.MorseOrderGlue
public import TwoLink.External.MorseFlow

/-!
# Transporting a descending cutoff through a regular band
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}
variable {b e : X → ℝ}
variable {a c d : ℝ} {U : Set ℝ}

namespace Trivialization

variable (T : Trivialization n f a d)

def base (y : X) : X := T.back (y,f y-a)

lemma base_height (hy : f y ∈ Icc a d) : f (T.base y) = a := by
  have h : f y - (f y-a) ∈ Icc a d := by
    rw [sub_sub_cancel]; exact left_mem_Icc.mpr (hy.1.trans hy.2)
  rw [base,T.back_height hy h,sub_sub_cancel]

lemma base_eq (had : a ≤ d) (hy : f y = a) : T.base y = y := by
  rw [base,hy,sub_self,T.back_center (hy.symm ▸ left_mem_Icc.mpr had)]

lemma base_smooth (hf : Smooth n f) (hy : f y ∈ Icc a d) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ T.base y := by
  have h : f y - (f y-a) ∈ Icc a d := by
    rw [sub_sub_cancel]; exact left_mem_Icc.mpr (hy.1.trans hy.2)
  exact (T.back_smooth hy h).comp y (contMDiffAt_id.prodMk ((hf y).sub contMDiffAt_const))

lemma base_curve (hy : f y ∈ Icc a d) :
    ∃ L : Direction n f y, ∀ᶠ t in 𝓝 (0:ℝ), T.base (L.path t) = T.base y := by
  have h : f y - (f y-a) ∈ Icc a d := by
    rw [sub_sub_cancel]; exact left_mem_Icc.mpr (hy.1.trans hy.2)
  have he := T.base_height hy
  have hz := T.forward (T.base y) (he.symm ▸ left_mem_Icc.mpr (hy.1.trans hy.2)) (f y-a)
    (by rw [he,add_sub_cancel]; exact hy)
  let q (t : ℝ) := (T.base y,f y-a+t)
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel n) ∞ q 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.add contMDiffAt_id)
  have hq : q 0 = (T.base y,f y-a) := Prod.ext rfl (add_zero _)
  have hv : Valid n f 1 T.go T.back (q 0) := hq.symm ▸ hz
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), f (T.go (q t)) = f y+t ∧ T.base (T.go (q t)) = T.base y := by
    filter_upwards [hs.continuousAt.eventually hv] with t ht
    have h₁ : f (T.go (q t)) = f y+t := by
      rw [ht.2.1]
      dsimp [q]
      rw [he]
      ring
    exact ⟨h₁,by rw [base,h₁,show f y + t - a = (q t).2 by dsimp [q]; ring]; exact ht.2.2⟩
  refine ⟨⟨T.go ∘ q,?_,hv.smooth.comp 0 hs,hh.mono fun _ h => h.1⟩,hh.mono fun _ h => h.2⟩
  rw [comp_apply,hq,base,T.go_back hy h]

def carry (hf : Smooth n f) (hb : Smooth n b) (h : ∀ y, b y ∈ Icc 0 1) :
    Mask n f (Icc a d) where
  w := b ∘ T.base
  bound _ := h _
  smooth y hy := (hb _).comp y (T.base_smooth hf hy)
  down y hy _ := by
    obtain ⟨L,hl⟩ := T.base_curve hy
    exact Descends.along L (c := b (T.base y)) (hl.mono fun _ ht => congrArg b ht)

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem bridge {s t : ℝ} (M : Mask n f (Icc s t)) (hf : Smooth n f)
    (hc : c ∈ Icc a d) {K : Set X} (hk : IsCompact K) (hK : ∀ y ∈ K, f y = c)
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (T.base y), M.w z = 1) :
    ∃ O : Mask n f (Icc a d), (∀ y, f y = a → FitsAt M.w O.w y) ∧
      (∀ y ∈ K, ∀ᶠ z in 𝓝 y, O.w z = 1) := by
  let _ := ChartedSpace.locallyCompactSpace (E n) X
  let V := interior {z | M.w z = 1}
  have hm (y : X) (hy : y ∈ K) : f y ∈ Icc a d := by rwa [hK _ hy]
  have ht := hk.image_of_continuousOn
    (show ContinuousOn T.base K from fun y hy =>
      (T.base_smooth hf (hm y hy)).continuousAt.continuousWithinAt)
  have hd : Disjoint Vᶜ (T.base '' K) := by
    rw [disjoint_right]
    rintro _ ⟨y,hy,rfl⟩ hn
    exact hn (mem_interior_iff_mem_nhds.mpr (h _ hy))
  obtain ⟨b,h₀,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := ⊤) (isOpen_interior (s := {z | M.w z = 1})).isClosed_compl ht.isClosed hd
  refine ⟨T.carry hf b.contMDiff hb,?_,?_⟩
  · intro y hy
    by_cases hv : y ∈ V
    · exact Or.inl (mem_interior_iff_mem_nhds.mp hv)
    right
    have had := hc.1.trans hc.2
    have hp := (T.base_smooth hf (hy.symm ▸ left_mem_Icc.mpr had : f y ∈ Icc a d)).continuousAt
    exact hp.eventually (h₀.filter_mono (nhds_le_nhdsSet
      (show T.base y ∈ Vᶜ by rw [T.base_eq had hy]; exact hv)))
  intro y hy
  exact (T.base_smooth hf (hm _ hy)).continuousAt.eventually
    (h₁.filter_mono (nhds_le_nhdsSet (show T.base y ∈ T.base '' K from ⟨_,hy,rfl⟩)))

end Trivialization
end TwoLink.External.Morse
