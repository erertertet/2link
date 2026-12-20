module

public import TwoLink.External.MorseOrderDrop
public import TwoLink.External.MorseOrderChange
public import TwoLink.External.MorseFlowLocal

/-!
# A test for preserving regularity under a localized height change

It is enough to find at each regular point one smooth curve with unit
height speed and nonpositive rate of change of the cutoff. No coherent
choice of these curves, vector field or differential equation is needed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}
variable {b e : X → ℝ}

structure Direction (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (x : X) where
  path : ℝ → X
  zero : path 0 = x
  smooth : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) ∞ path 0
  height : ∀ᶠ t in 𝓝 (0:ℝ), f (path t) = f x + t

namespace Direction

variable (L : Direction n f x)

lemma deriv : HasDerivAt (f ∘ L.path) 1 0 :=
  ((hasDerivAt_id' (0:ℝ)).const_add (f x)).congr_of_eventuallyEq L.height

include L in
lemma regular (hf : Smooth n f) : ¬ Critical n f x := by
  intro hc
  have he := mvfderiv_comp 0 ((hf _).mdifferentiableAt (by simp))
    (L.smooth.mdifferentiableAt (by simp))
  have h : mvfderiv (𝓡 n) f (L.path 0) = 0 := by rw [L.zero]; exact hc
  rw [h,ContinuousLinearMap.zero_comp,mvfderiv_eq_fderiv,L.deriv.hasFDerivAt.fderiv] at he
  have hv := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1)
  simp at hv

theorem of_regular [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) (hx : ¬ Critical n f x) :
    Nonempty (Direction n f x) := by
  obtain ⟨U,_,hu,⟨A⟩⟩ := LocalShift.at_regular hf hx
  have hp : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel n) ∞ (fun t : ℝ => (x,t)) 0 :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact ⟨⟨_,A.center _ hu,(A.smooth _ hu).self_of_nhds.comp 0 hp,
    hp.continuousAt.eventually (A.change _ hu)⟩⟩

lemma test (hg : Smooth n g) {d : ℝ} (hd : 0 < d) (h : HasDerivAt (g ∘ L.path) d 0) :
    ¬ Critical n g x := by
  intro hc
  have he := mvfderiv_comp 0 ((hg _).mdifferentiableAt (by simp))
    (L.smooth.mdifferentiableAt (by simp))
  have h' : mvfderiv (𝓡 n) g (L.path 0) = 0 := by rw [L.zero]; exact hc
  rw [h',ContinuousLinearMap.zero_comp,mvfderiv_eq_fderiv,h.hasFDerivAt.fderiv] at he
  have hv := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1)
  exact hd.ne' (by simpa using hv)

end Direction

def Descends (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f b : X → ℝ) (x : X) : Prop :=
  ∃ L : Direction n f x, ∃ k ≤ 0, HasDerivAt (b ∘ L.path) k 0

namespace Descends

lemma along (L : Direction n f x) {c : ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), b (L.path t) = c) :
    Descends n f b x := ⟨L,0,le_rfl,(hasDerivAt_const _ c).congr_of_eventuallyEq h⟩

lemma const [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) (hx : ¬ Critical n f x)
    {c : ℝ} (h : ∀ᶠ z in 𝓝 x, b z = c) : Descends n f b x := by
  obtain ⟨L⟩ := Direction.of_regular hf hx
  apply along L
  exact L.smooth.continuousAt.eventually (L.zero.symm ▸ h)

lemma congr (hb : Descends n f b x) (h : e =ᶠ[𝓝 x] b) : Descends n f e x := by
  obtain ⟨L,k,hk,hd⟩ := hb
  have ht := L.smooth.continuousAt.tendsto
  rw [L.zero] at ht
  exact ⟨L,k,hk,hd.congr_of_eventuallyEq (ht.eventually h)⟩

variable {a c : ℝ}

lemma regular (hb : Descends n f b x) (h : b x ∈ Icc 0 1) (D : Drop a r c)
    (hg : Smooth n g) (he : ∀ᶠ z in 𝓝 x, g z = f z - b z * D.D (f z)) :
    ¬ Critical n g x := by
  obtain ⟨L,k,hk,hd⟩ := hb
  have ht := L.smooth.continuousAt.tendsto
  rw [L.zero] at ht
  have he' : g ∘ L.path =ᶠ[𝓝 (0:ℝ)] (f ∘ L.path) - (b ∘ L.path) * (D.D ∘ (f ∘ L.path)) :=
    ht.eventually he
  have ha := (D.smooth.differentiable (by simp) (f x)).hasDerivAt
  have hc' := ha.comp_of_eq 0 L.deriv (by simp [L.zero])
  apply L.test hg _ ((L.deriv.sub (hd.mul hc')).congr_of_eventuallyEq he')
  simp only [comp_apply,L.zero,mul_one]
  have hl := mul_le_of_le_one_left (D.bound (f x)).1 h.2
  linarith [mul_nonpos_of_nonpos_of_nonneg hk (D.nonneg (f x)),(D.bound (f x)).2]

end Descends
end TwoLink.External.Morse
