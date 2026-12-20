module

public import TwoLink.External.MorseFlow

/-!
# Prescribing local height shifts on two separate levels
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

structure EndShift (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (a : ℝ) where
  U : Set X
  opened : IsOpen U
  covers : ∀ x, f x = a → x ∈ U
  lift : LocalShift n f U

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {a b : ℝ}

namespace EndShift

variable (A : EndShift n f a) (B : EndShift n f b)

theorem combine (hf : Continuous f) (h : a < b) :
    ∃ (U : Set X) (L : LocalShift n f U), IsOpen U ∧ f ⁻¹' {a,b} ⊆ U ∧
      (∀ x, f x = a → L.go =ᶠ[𝓝 (x,(0:ℝ))] A.lift.go) ∧
      (∀ x, f x = b → L.go =ᶠ[𝓝 (x,(0:ℝ))] B.lift.go) := by
  let c := (a+b)/2
  have ha : a < c := by unfold c; linarith
  have hb : c < b := by unfold c; linarith
  let V := A.U ∩ f ⁻¹' Iio c
  let W := B.U ∩ f ⁻¹' Ioi c
  have hv : IsOpen V := A.opened.inter (isOpen_Iio.preimage hf)
  have hw : IsOpen W := B.opened.inter (isOpen_Ioi.preimage hf)
  let G (z : X × ℝ) := if f z.1 < c then A.lift.go z else B.lift.go z
  have he {x : X} (hx : x ∈ V) : G =ᶠ[𝓝 (x,(0:ℝ))] A.lift.go := by
    filter_upwards [(hv.preimage continuous_fst).eventually_mem hx] with q hq
    exact ite_eq_left hq.2
  have he' {x : X} (hx : x ∈ W) : G =ᶠ[𝓝 (x,(0:ℝ))] B.lift.go := by
    filter_upwards [(hw.preimage continuous_fst).eventually_mem hx] with q hq
    exact ite_eq_right (not_lt.mpr (le_of_lt hq.2))
  have hV (x : X) (hx : f x = a) : x ∈ V := ⟨A.covers _ hx,hx.trans_lt ha⟩
  have hW (x : X) (hx : f x = b) : x ∈ W := ⟨B.covers _ hx,hb.trans_eq hx.symm⟩
  have hc : f ⁻¹' {a,b} ⊆ V ∪ W := by
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl (hV x hx)
    exact Or.inr (hW x hx)
  refine ⟨V ∪ W,⟨G,?_,?_,?_⟩,hv.union hw,hc,
    fun x hx => he (hV x hx),fun x hx => he' (hW x hx)⟩
  · rintro x (hx|hx)
    · exact (he hx).self_of_nhds.trans (A.lift.center x hx.1)
    exact (he' hx).self_of_nhds.trans (B.lift.center x hx.1)
  · rintro x (hx|hx)
    · filter_upwards [A.lift.smooth _ hx.1,eventually_eventually_nhds.mpr (he hx)] with z h₁ h₂
      exact h₁.congr_of_eventuallyEq h₂
    filter_upwards [B.lift.smooth _ hx.1,eventually_eventually_nhds.mpr (he' hx)] with z h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂
  rintro x (hx|hx)
  · filter_upwards [A.lift.change _ hx.1,he hx] with z h₁ h₂
    exact (congrArg f h₂).trans h₁
  filter_upwards [B.lift.change _ hx.1,he' hx] with z h₁ h₂
  exact (congrArg f h₂).trans h₁

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem step (hf : Smooth n f) (h : a < b)
    (hk : IsCompact (f ⁻¹' Icc a b)) (hr : ∀ x, f x ∈ Icc a b → ¬ Critical n f x) :
    ∃ T : Step n f (f ⁻¹' Icc a b),
      (∀ x, f x = a → T.go =ᶠ[𝓝 (x,(0:ℝ))] A.lift.go) ∧
      (∀ x, f x = b → T.go =ᶠ[𝓝 (x,(0:ℝ))] B.lift.go) := by
  obtain ⟨U,L,ho,hs,ha,hb⟩ := A.combine B hf.continuous h
  obtain ⟨F,hF,he⟩ := L.extend ho (((isClosed_singleton (x := b)).insert a).preimage
    hf.continuous) hs
  obtain ⟨G,hG,he'⟩ := F.complete hf hk hr
  obtain ⟨T,hT⟩ := G.step hk hG
  have hh (x : X) (hx : f x ∈ ({a,b} : Set ℝ)) :
      T.go =ᶠ[𝓝 (x,(0:ℝ))] L.go := by
    rw [hT]
    exact (he' x (hF hx)).trans (he x hx)
  exact ⟨T,fun x hx => (hh x (Or.inl hx)).trans (ha x hx),
    fun x hx => (hh x (Or.inr hx)).trans (hb x hx)⟩

end EndShift
end TwoLink.External.Morse
