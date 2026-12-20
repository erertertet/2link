module

public import TwoLink.External.MorseOrderAdjacent
public import TwoLink.External.MorseOrderExtreme
public import TwoLink.External.MorseOrderReflect

/-!
# Exchanging two adjacent critical values in dimension three
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

namespace Normal

variable [T2Space X] [IsManifold (𝓡 n) ∞ X] [SecondCountableTopology X]
  (L : Normal n f x) (U : Normal n f y) {d e : ℝ}

theorem pass_raise (hf : Smooth n f) (hi : n-L.index = 1) (hj : U.index < n)
    (hs : f x < f y) {p : ℝ} (hp : 0 < p)
    (hk : IsCompact (f ⁻¹' Icc (f x-p) (f y+p)))
    (hr : ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-p) (hb : f y+p < 1) :
    ∃ q ∈ Ioo (f y) (f y+p), ∀ r ∈ Ioo (f x) q, ∃ g, Revalue n f g x r := by
  obtain ⟨A,hA⟩ := U.reflected
  obtain ⟨B,hB⟩ := L.reflected
  have hm (z : X) : reflect f z ∈ Icc (reflect f y-p) (reflect f x+p) ↔
      f z ∈ Icc (f x-p) (f y+p) := by
    simp only [reflect,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have hK : IsCompact (reflect f ⁻¹' Icc (reflect f y-p) (reflect f x+p)) := by
    rwa [show reflect f ⁻¹' Icc (reflect f y-p) (reflect f x+p) =
      f ⁻¹' Icc (f x-p) (f y+p) from Set.ext hm]
  have ha' : 0 < reflect f y-p := by rw [reflect]; linarith
  have hb' : reflect f x+p < 1 := by rw [reflect]; linarith
  obtain ⟨q,hq,h⟩ := A.pass_lower_fixed B (reflect_smooth hf)
    (by omega) (hB.trans hi) (by simp only [reflect]; linarith) hp hK
    (fun z hz hc => (hr _ ((hm _).mp hz) ((reflect_critical hf).mp hc)).symm)
    ha' hb'
  have h₁ := hq.1
  have h₂ := hq.2
  simp only [reflect] at h₁ h₂
  refine ⟨1-q,⟨by linarith,by linarith⟩,?_⟩
  intro r hv
  obtain ⟨g,hg,hg'⟩ := h (1-r) ⟨by linarith [hv.2],by rw [reflect]; linarith [hv.1]⟩
  exact ⟨_,hg.unreflect hf (ha'.trans hq.1) hg'⟩

end Normal

namespace Swap

variable [T2Space X] [IsManifold (𝓡 n) ∞ X] [SecondCountableTopology X]
  (L : Normal n f x) (U : Normal n f y)

/-- Equal indices may be exchanged as well, for a prescribed order within each index. -/
theorem adjacent (hf : Smooth n f) (hcx : Critical n f x) (hcy : Critical n f y)
    (hx : Nondegenerate n f x) (hy : Nondegenerate n f y) (hd : n = 3)
    (hi : U.index ≤ L.index) (hs : f x < f y) {p : ℝ} (hp : 0 < p)
    (hk : IsCompact (f ⁻¹' Icc (f x-p) (f y+p)))
    (hr : ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical n f z → z = x ∨ z = y)
    (ha : 0 < f x-p) (hb : f y+p < 1) :
    (∃ r ∈ Ioo (f x-p) (f x), ∃ g, Revalue n f g y r) ∨
    (∃ r ∈ Ioo (f y) (f y+p), ∃ g, Revalue n f g x r) := by
  by_cases h₀ : U.index = 0
  · obtain ⟨r,hl,hu⟩ := exists_between (show f x-p < f x by linarith)
    exact Or.inl ⟨r,⟨hl,hu⟩,U.lower h₀ hf hcy hy (by linarith)
      ⟨ha.trans hl,hu.trans hs⟩⟩
  by_cases h₃ : L.index = n
  · obtain ⟨r,hl,hu⟩ := exists_between (show f y < f y+p by linarith)
    exact Or.inr ⟨r,⟨hl,hu⟩,L.raise h₃ hf hcx hx (by linarith)
      ⟨hs.trans hl,hu.trans hb⟩⟩
  by_cases h₁ : U.index = 1
  · obtain ⟨q,hq,h⟩ := L.pass_lower U hf (by omega) h₁ hs hp hk hr ha hb
    obtain ⟨r,hl,hu⟩ := exists_between hq.2
    exact Or.inl ⟨r,⟨hq.1.trans hl,hu⟩,h _ ⟨hl,hu.trans hs⟩⟩
  have := L.le
  obtain ⟨q,hq,h⟩ := L.pass_raise U hf (by omega) (by omega) hs hp hk hr ha hb
  obtain ⟨r,hl,hu⟩ := exists_between hq.1
  exact Or.inr ⟨r,⟨hl,hu.trans hq.2⟩,h _ ⟨hs.trans hl,hu⟩⟩

end Swap
end TwoLink.External.Morse
