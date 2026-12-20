module

public import TwoLink.External.MorseCancelWeight
public import TwoLink.External.MorseCancelStripeInverse

/-!
# Localizing the overlap of two compact curves to their unique crossing
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function
open Hyperbola
open scoped RealInnerProductSpace

open SurgerySpace Manifold
open scoped Manifold
open Hyperbola

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
open NormalForm

namespace Stripe

variable (T U : Stripe X) {x v : E 1} {q : Sphere 1} {z : X} {δ : ℝ}

lemma near_intersection [T2Space X] (h : ∀ y ∈ T.tube.trace ∩ U.tube.trace, y = z)
    {P : X → Prop} (hP : ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ y, T.square δ y < 2*δ → U.square δ y < 2*δ → P y := by
  obtain ⟨V,hv,ho,hz⟩ := mem_nhds_iff.mp hP
  let s := min (limit T.d) (limit U.d)/2
  have ht := limit_pos T.pos
  have hu := limit_pos U.pos
  have hs : 0 < s := by unfold s; positivity
  have hl : s < limit T.d := by unfold s; linarith [min_le_left (limit T.d) (limit U.d)]
  have hr : s < limit U.d := by unfold s; linarith [min_le_right (limit T.d) (limit U.d)]
  let K := ({y ∈ T.patch | ‖T.read y‖ ≤ s} ∩ {y ∈ U.patch | ‖U.read y‖ ≤ s}) ∩ Vᶜ
  have hk : IsCompact K :=
    ((T.compact_strip hl).inter (U.compact_strip hr)).inter_right ho.isClosed_compl
  let m : X → ℝ := fun y => ‖T.read y‖^2+‖U.read y‖^2
  have hc : ContinuousOn m K := by
    intro y hy
    exact (((T.read_smooth hy.1.1.1).continuousAt.norm.pow 2).add
      ((U.read_smooth hy.1.2.1).continuousAt.norm.pow 2)).continuousWithinAt
  have he : ∃ ε > 0, ∀ y ∈ K, ε ≤ m y := by
    by_cases hn : K.Nonempty
    · obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hn hc
      refine ⟨m y,?_,fun _ h => hmin h⟩
      by_contra! hm
      unfold m at hm
      have hy' : y ∈ T.tube.trace ∩ U.tube.trace :=
        ⟨(T.read_zero hy.1.1.1).mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖U.read y‖])),
          (U.read_zero hy.1.2.1).mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T.read y‖]))⟩
      exact hy.2 ((h y hy').symm ▸ hz)
    exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩
  obtain ⟨ε,hε,hm⟩ := he
  filter_upwards [T.small_radius,U.small_radius,Ioo_mem_nhdsGT (show 0 < s^2/2 by positivity),
    Ioo_mem_nhdsGT (show 0 < ε/4 by positivity)] with δ hT hU h₁ h₂ y hy hy'
  obtain ⟨h₃,h₄,_⟩ := hT.square_small hy
  obtain ⟨h₅,h₆,_⟩ := hU.square_small hy'
  apply hv
  by_contra hn
  have hh : y ∈ K :=
    ⟨⟨⟨h₃,by nlinarith [h₁.2]⟩,h₅,by nlinarith [h₁.2]⟩,hn⟩
  specialize hm y hh
  unfold m at hm
  linarith [h₂.2]

lemma near_origin {P : E 1 × E 1 → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x v : E 1, ‖x‖^2 < 4*δ → ‖v‖^2 < 4*δ → P (x,v) := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r^2/4 by positivity)] with δ hδ x v hx hv
  apply hh
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  exact ⟨by nlinarith [hδ.2],by nlinarith [hδ.2]⟩

end Stripe
end TwoLink.External.Morse.Cancellation
