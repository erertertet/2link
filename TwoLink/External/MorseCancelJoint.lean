module

public import TwoLink.External.MorseCancelSlices
public import TwoLink.External.MorseCancelNarrow

/-!
# Uniform product coordinates and angular control at an isolated crossing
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

def Turn (g : SquarePlane → X) (p : SquarePlane) : Prop :=
  p.2 ≠ 0 → ∃ s < 0, HasDerivAt (fun t : ℝ =>
    latitude (T.tube.base (g (p.1,0))) (T.tube.base (g (p.1,(1+t) • p.2)))) s 0

structure Joint (g : SquarePlane → X) (δ : ℝ) : Prop where
  radius : T.Radius δ
  partner : U.Radius δ
  left : ∀ y, T.square δ y < 2*δ → U.square δ y < 2*δ → g (T.axes U y) = y
  good : ∀ x v : E 1, ‖x‖^2 < 4*δ → ‖v‖^2 < 4*δ →
    ContMDiffAt 𝓘(ℝ,SquarePlane) (𝓡 2) ∞ g (x,v) ∧
    g (x,v) ∈ T.patch ∧ g (x,v) ∈ U.patch ∧ T.axes U (g (x,v)) = (x,v)
  angle : ∀ x v : E 1, ‖x‖^2 < 4*δ → ‖v‖^2 < 4*δ → T.Turn g (x,v)

lemma near_angle {g : SquarePlane → X} (hz : z ∈ T.tube.trace ∩ U.tube.trace)
    (h : Change (𝓡 2) 𝓘(ℝ,SquarePlane) (T.axes U) g z 0) :
    ∀ᶠ p in 𝓝 (0:SquarePlane), T.Turn g p := by
  let q := T.tube.base ∘ g
  have hm : g 0 ∈ T.patch := h.other.symm ▸ T.tube.trace_subset hz.1
  have hu : g 0 ∈ U.patch := h.other.symm ▸ U.tube.trace_subset hz.2
  have hj : ContDiffAt ℝ ∞ (fun p => (q p).val) 0 :=
    ((sphere_val_smooth 1 _).comp 0 ((T.smooth.base hm).comp 0 h.backward.self_of_nhds)).contDiffAt
  let r : E 2 → E 1 := fun y => U.read (T.draw 0 (unit y))
  have he : T.draw 0 (unit (q 0).val) = g 0 := by
    rw [unit_val_eq]
    have hx : T.read (g 0) = 0 := congrArg Prod.fst h.right.self_of_nhds
    exact (congrArg (fun x => T.draw x (q 0)) hx.symm).trans (T.draw_read hm)
  have hr : DifferentiableAt ℝ r (q 0).val := by
    have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y => T.draw 0 (unit y)) (q 0).val :=
      (T.draw_smooth (by rw [norm_zero]; exact limit_pos T.pos) (unit (q 0).val)).comp (q 0).val
        (f := fun y => ((0:E 1),unit y))
        (contMDiffAt_const.prodMk (unit_smooth (sphere_ne (q 0))))
    have hh := U.read_smooth (z := T.draw 0 (unit (q 0).val)) (he.symm ▸ hu)
    exact ((hh.comp (q 0).val hs).contDiffAt).differentiableAt (by simp)
  refine slice_decrease q hj hr ?_
  have ht : Tendsto (fun v : E 1 => ((0:E 1),v)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually h.right,
    ht.eventually (h.symm.tends.eventually (T.patch_open.eventually_mem (T.tube.trace_subset hz.1)))]
    with v hv hh
  have hx : T.read (g (0,v)) = 0 := congrArg Prod.fst hv
  have hd : T.draw 0 (q (0,v)) = g (0,v) :=
    (congrArg (fun x => T.draw x (q (0,v))) hx.symm).trans (T.draw_read hh)
  dsimp only [r,id]
  rw [unit_val_eq,hd]
  exact congrArg Prod.snd hv

lemma near_joint [T2Space X] {g : SquarePlane → X}
    (hz : z ∈ T.tube.trace ∩ U.tube.trace)
    (hu : ∀ y ∈ T.tube.trace ∩ U.tube.trace, y = z)
    (h : Change (𝓡 2) 𝓘(ℝ,SquarePlane) (T.axes U) g z 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), T.Joint U g δ := by
  have hm := T.patch_open.eventually_mem (T.tube.trace_subset hz.1)
  have hn := U.patch_open.eventually_mem (U.tube.trace_subset hz.2)
  have hs := h.backward.and ((h.symm.tends.eventually hm).and ((h.symm.tends.eventually hn).and h.right))
  filter_upwards [T.small_radius,U.small_radius,T.near_intersection U hu h.left,
    near_origin hs,near_origin (T.near_angle U hz h)] with δ hT hU hl hg ha
  exact ⟨hT,hU,hl,hg,ha⟩

theorem joint_exists [IsManifold (𝓡 2) ∞ X] [T2Space X]
    (ht : T.tube.Transverse U.tube) (hu : ∃! y, y ∈ T.tube.trace ∩ U.tube.trace) :
    ∃ δ g, T.Joint U g δ ∧ U.Joint T (g ∘ Prod.swap) δ := by
  obtain ⟨z,hz,hh⟩ := hu
  obtain ⟨g,hg⟩ := T.inverse_axes U hz (ht z hz)
  have ha := T.near_joint U hz hh hg
  have hb := U.near_joint T (z := z) ⟨hz.2,hz.1⟩ (fun y hy => hh y ⟨hy.2,hy.1⟩)
    (T.inverse_swap U hg)
  obtain ⟨δ,hδ,hδ'⟩ := (ha.and hb).exists
  exact ⟨δ,g,hδ,hδ'⟩

end Stripe
end TwoLink.External.Morse.Cancellation
