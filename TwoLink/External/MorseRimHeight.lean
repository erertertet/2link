module

public import TwoLink.External.MorseRimCollar
public import TwoLink.External.MorseDistinct
public import TwoLink.External.MorseLemma

/-!
# Morse heights on compact three-dimensional fibre domains
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

attribute [local instance] hausdorff manifold countable

structure Height (B : FibreBody) where
  f : B.X → ℝ
  smooth : Morse.Smooth 3 f
  pos : ∀ x, 0 < f x
  mem : ∀ x, x ∈ B.K ↔ f x ≤ 1
  interior : ∀ x, x ∈ interior B.K ↔ f x < 1
  rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, f (B.c (x,t)) = 1-t
  morse : Morse.MorseOn 3 f B.K
  finite : (Morse.points 3 f B.K).Finite
  distinct : InjOn f (Morse.points 3 f B.K)

variable {B : FibreBody} {f : B.X → ℝ}

lemma rim_regular (hf : Morse.Smooth 3 f)
    (hr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, f (B.c (x,t)) = 1-t)
    {y : B.X} (hy : y ∈ frontier B.K) : ¬Morse.Critical 3 f y := by
  rw [B.boundary] at hy
  obtain ⟨x,rfl⟩ := hy
  let j (t : ℝ) := (x,t)
  have hj : ContMDiffAt 𝓘(ℝ,ℝ) RimModel ∞ j 0 := contMDiffAt_const.prodMk contMDiffAt_id
  have hd := (B.smooth x).self_of_nhds.comp 0 hj
  have he : f ∘ B.c ∘ j =ᶠ[𝓝 (0:ℝ)] fun t => 1-t := hr.mono fun _ ht => ht x
  have ha := mvfderiv_comp 0 ((hf _).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))
  intro h
  rw [show mvfderiv (𝓡 3) f ((B.c ∘ j) 0) = 0 from h,ContinuousLinearMap.zero_comp,
    mvfderiv_eq_fderiv,he.fderiv_eq] at ha
  have h₁ := DFunLike.congr_fun ha ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,
    show fderiv ℝ (fun t : ℝ => 1-t) 0 = -ContinuousLinearMap.id ℝ ℝ from
      ((hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).const_sub 1).fderiv] at h₁
  exact (by norm_num : -(1:ℝ) ≠ 0) h₁

namespace Height

variable (H : B.Height)

lemma boundary (x : B.X) : x ∈ frontier B.K ↔ H.f x = 1 := by
  rw [B.compact.isClosed.frontier_eq,Set.mem_sdiff,H.mem,H.interior]
  exact ⟨fun h => h.1.eq_of_not_lt h.2,fun h => ⟨h.le,h.not_lt⟩⟩

lemma regular {x : B.X} (hx : H.f x = 1) : ¬Morse.Critical 3 H.f x :=
  rim_regular H.smooth H.rim ((H.boundary x).mpr hx)

lemma critical_interior {x : B.X} (hx : x ∈ Morse.points 3 H.f B.K) :
    x ∈ _root_.interior B.K := by
  apply (H.interior x).mpr
  exact ((H.mem x).mp hx.1).lt_of_ne (fun h => H.regular h hx.2)

lemma normal {x : B.X} (hx : x ∈ Morse.points 3 H.f B.K) :
    Nonempty (Morse.Normal 3 H.f x) := (H.morse _ hx).normal H.smooth hx.2

lemma compact_sublevel {a : ℝ} (ha : a ≤ 1) : IsCompact (H.f ⁻¹' Iic a) :=
  B.compact.of_isClosed_subset (isClosed_Iic.preimage H.smooth.continuous)
    (fun x hx => (H.mem x).mpr (le_trans hx ha))

lemma compact_band (a : ℝ) {b : ℝ} (hb : b ≤ 1) : IsCompact (H.f ⁻¹' Icc a b) :=
  B.compact.of_isClosed_subset (isClosed_Icc.preimage H.smooth.continuous)
    (fun x hx => (H.mem x).mpr (le_trans hx.2 hb))

end Height
end TwoLink.External.FibreBody
