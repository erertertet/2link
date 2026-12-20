module

public import TwoLink.External.MorseCancelJoint

/-!
# Spherical coordinates for the moving center of a handle

For a fixed normal coordinate x, the attaching circle selects a unique
point on the spherical fiber. Away from that point and within the
overlap, there is an angular motion decreasing the latitude and
increasing squared distance to the attaching curve.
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

structure Bearing (δ : ℝ) where
  center : E 1 → Sphere 1
  sq : E 1 → Sphere 1 → ℝ
  center_smooth : ∀ x, ‖x‖^2 < 4*δ → ContMDiffAt (𝓡 1) (𝓡 1) ∞ center x
  sq_smooth : ∀ x, ‖x‖^2 < 4*δ → ∀ q, ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞
    (fun z : E 1 × Sphere 1 => sq z.1 z.2) (x,q)
  bound : ∀ x q, sq x q ∈ Icc 0 (4*δ)
  zero : ∀ x, ‖x‖^2 < 4*δ → sq x (center x) = 0
  move : ∀ x, ‖x‖^2 < 2*δ → ∀ q, sq x q < 2*δ → q ≠ center x →
    ∃ c : ℝ → Sphere 1, c 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ c 0 ∧
      (∃ s < 0, HasDerivAt (latitude (center x) ∘ c) s 0) ∧
      ∃ s > 0, HasDerivAt (sq x ∘ c) s 0

namespace Stripe.Joint

variable {T U : Stripe X} {g : SquarePlane → X} {δ : ℝ} (C : T.Joint U g δ)
  {x v : E 1}

def anchor (T : Stripe X) (g : SquarePlane → X) (x : E 1) := T.tube.base (g (x,0))

include C

lemma plus : 0 < δ := C.radius.positive

lemma read_first (hx : ‖x‖^2 < 4*δ) (hv : ‖v‖^2 < 4*δ) : T.read (g (x,v)) = x :=
  congrArg Prod.fst (C.good x v hx hv).2.2.2

lemma read_second (hx : ‖x‖^2 < 4*δ) (hv : ‖v‖^2 < 4*δ) : U.read (g (x,v)) = v :=
  congrArg Prod.snd (C.good x v hx hv).2.2.2

lemma site_eq (hx : ‖x‖^2 < 4*δ) (hv : ‖v‖^2 < 4*δ) :
    T.draw x (T.tube.base (g (x,v))) = g (x,v) :=
  (congrArg (fun a => T.draw a (T.tube.base (g (x,v)))) (C.read_first hx hv).symm).trans
    (T.draw_read (C.good x v hx hv).2.1)

lemma center_ok (hx : ‖x‖^2 < 4*δ) :
    U.square δ (T.draw x (anchor T g x)) = 0 := by
  have hv : ‖(0:E 1)‖^2 < 4*δ := by simpa using (show 0 < 4*δ by linarith [C.plus])
  have hm := C.good x 0 hx hv
  rw [anchor,C.site_eq hx hv,square,ite_eq_left hm.2.2.1,C.read_second hx hv,norm_zero]
  norm_num
  exact sat_low C.plus (by linarith [C.plus])

lemma center_angular (hx : ‖x‖^2 < 4*δ) :
    ContMDiffAt (𝓡 1) (𝓡 1) ∞ (anchor T g) x := by
  have hm := C.good x 0 hx (by simpa using (show 0 < 4*δ by linarith [C.plus]))
  exact ((T.smooth.base hm.2.1).comp (x,(0:E 1)) hm.1).comp x
    (f := fun y => (y,(0:E 1))) (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt

lemma site_square (hx : ‖x‖^2 < 4*δ) (hv : ‖v‖^2 < 2*δ) :
    U.square δ (T.draw x (T.tube.base (g (x,v)))) = ‖v‖^2 := by
  have hh : ‖v‖^2 < 4*δ := by linarith [C.plus]
  rw [C.site_eq hx hh,square,ite_eq_left (C.good _ _ hx hh).2.2.1,C.read_second hx hh,
    sat_low C.plus hv.le]

lemma rotation (hx' : ‖x‖^2 < 2*δ) (q : Sphere 1) (hv : U.square δ (T.draw x q) < 2*δ)
    (hq : q ≠ anchor T g x) :
    ∃ c : ℝ → Sphere 1, c 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ c 0 ∧
      (∃ s < 0, HasDerivAt (latitude (anchor T g x) ∘ c) s 0) ∧
      ∃ s > 0, HasDerivAt (fun t => U.square δ (T.draw x (c t))) s 0 := by
  have hx : ‖x‖^2 < 4*δ := by linarith [C.plus]
  let v := U.read (T.draw x q)
  have hv' : ‖v‖^2 < 2*δ := (C.partner.square_small hv).2.1
  have hw : ‖v‖^2 < 4*δ := by linarith [C.plus]
  have hz : T.square δ (T.draw x q) < 2*δ := by
    rw [C.radius.square_draw hx'.le]
    exact hx'
  have he : g (x,v) = T.draw x q := by
    have hl := C.left _ hz hv
    rwa [axes,T.read_draw (C.radius.small_norm hx.le)] at hl
  have hh : T.tube.base (g (x,v)) = q := by rw [he,T.base_draw]
  have hn : v ≠ 0 := fun h => hq (hh.symm.trans (congrArg (fun u => T.tube.base (g (x,u))) h))
  let u : ℝ → E 1 := fun t => (1+t) • v
  have hu : ContDiffAt ℝ ∞ u 0 := by unfold u; fun_prop
  have h0 : u 0 = v := by simp [u]
  have hg := C.good x (u 0) hx (by rwa [h0])
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t => T.tube.base (g (x,u t))) 0 :=
    ((T.smooth.base hg.2.1).comp (x,u 0) hg.1).comp 0
      (f := fun t => (x,u t)) (contDiffAt_const.prodMk hu).contMDiffAt
  refine ⟨_,by rw [h0,hh],hs,C.angle _ _ hx hw hn,2*‖v‖^2,by
    have := norm_pos_iff.mpr hn
    positivity,(grow_deriv v).congr_of_eventuallyEq ?_⟩
  have ht : Tendsto u (𝓝 0) (𝓝 v) := h0 ▸ hu.continuousAt.tendsto
  filter_upwards [ht.eventually ((continuousAt_id.norm.pow 2).eventually
    (gt_mem_nhds hv'))] with t ht'
  exact C.site_square hx ht'

def bearing [T2Space X] (C : T.Joint U g δ) : Bearing δ where
  center := anchor T g
  sq x q := U.square δ (T.draw x q)
  center_smooth _ hx := C.center_angular hx
  sq_smooth x hx q := (C.partner.square_smooth _).comp (x,q)
    (T.draw_smooth (C.radius.small_norm hx.le) q)
  bound _ _ := C.partner.square_bound _
  zero _ hx := C.center_ok hx
  move _ hx := C.rotation hx

end Stripe.Joint
end TwoLink.External.Morse.Cancellation
