module

public import TwoLink.External.MorseCancelPair
public import TwoLink.External.MorseCancelDirection
public import TwoLink.External.CurveTransverse

/-!
# Physical normal coordinates along a two-sided curve

The scalar coordinate in a tube is unbounded. Undoing the radial
compression puts this coordinate in the disk of a Morse face.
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

structure Stripe (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] where
  tube : Curve.Tube X
  smooth : tube.Smooth
  d : ℝ
  pos : 0 < d

namespace Stripe

variable (T U : Stripe X) {x v : E 1} {q : Sphere 1} {z : X} {δ : ℝ}

def shrink (t : ℝ) := compress 0 T.d (cylinderLine t)
def expand (x : E 1) := cylinderLine.symm ((compress 0 T.d).symm x)
def draw (x : E 1) (q : Sphere 1) := T.tube.map (q,T.expand x)
def read (z : X) := T.shrink (T.tube.scalar z)
def patch := range T.tube.map

lemma patch_open : IsOpen T.patch := T.tube.emb.isOpen_range

lemma shrink_zero : T.shrink 0 = 0 := by
  rw [shrink,map_zero,compress,OpenPartialHomeomorph.univBall_apply_zero]

lemma expand_zero : T.expand 0 = 0 := by
  rw [expand,compress,OpenPartialHomeomorph.univBall_symm_apply_center,map_zero]

lemma width_read (z : X) : ‖T.read z‖ < limit T.d := compress_small T.pos _

lemma expand_shrink (t : ℝ) : T.expand (T.shrink t) = t := by
  rw [expand,shrink,(compress 0 T.d).left_inv (compress_source _),
    cylinderLine.symm_apply_apply]

lemma shrink_expand (hx : ‖x‖ < limit T.d) : T.shrink (T.expand x) = x := by
  rw [expand,shrink,cylinderLine.apply_symm_apply]
  apply (compress 0 T.d).right_inv
  rw [compress_target 0 T.pos]
  exact mem_ball_zero_iff.mpr hx

lemma draw_mem (x : E 1) (q : Sphere 1) : T.draw x q ∈ T.patch := mem_range_self _

lemma draw_zero (q : Sphere 1) : T.draw 0 q = T.tube.core q := by
  rw [draw,T.expand_zero]
  rfl

lemma base_draw (x : E 1) (q : Sphere 1) : T.tube.base (T.draw x q) = q :=
  T.tube.base_map _ _

lemma read_draw (hx : ‖x‖ < limit T.d) (q : Sphere 1) : T.read (T.draw x q) = x := by
  rw [read,draw,T.tube.scalar_map,T.shrink_expand hx]

lemma draw_read (hz : z ∈ T.patch) : T.draw (T.read z) (T.tube.base z) = z := by
  rw [draw,read,T.expand_shrink]
  exact T.tube.coord_right hz

lemma read_zero (hz : z ∈ T.patch) : T.read z = 0 ↔ z ∈ T.tube.trace := by
  rw [← T.tube.scalar_zero hz,read]
  exact ⟨fun h => by rw [← T.expand_shrink (T.tube.scalar z),h,T.expand_zero],
    fun h => by rw [h,T.shrink_zero]⟩

lemma shrink_smooth : ContDiff ℝ ∞ T.shrink :=
  (compress_smooth _ _).comp cylinderLine.contDiff

lemma expand_smooth (hx : ‖x‖ < limit T.d) : ContDiffAt ℝ ∞ T.expand x :=
  cylinderLine.symm.contDiff.contDiffAt.comp _ (decompress_smooth T.d hx)

lemma read_smooth (hz : z ∈ T.patch) :
    ContMDiffAt (𝓡 2) (𝓡 1) ∞ T.read z :=
  T.shrink_smooth.contDiffAt.contMDiffAt.comp _ (T.smooth.scalar hz)

lemma draw_smooth (hx : ‖x‖ < limit T.d) (q : Sphere 1) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞
      (fun p : E 1 × Sphere 1 => T.draw p.1 p.2) (x,q) :=
  (T.smooth _).contMDiffAt.comp (x,q)
    (contMDiffAt_snd.prodMk ((T.expand_smooth hx).contMDiffAt.comp (g := T.expand) (f := Prod.fst) (x,q) contMDiffAt_fst))

lemma draw_continuous {s : Set (E 1)} (h : ∀ x ∈ s, ‖x‖ < limit T.d) :
    ContinuousOn (fun p : E 1 × Sphere 1 => T.draw p.1 p.2) (s ×ˢ univ) :=
  fun _ hp => (T.draw_smooth (h _ hp.1) _).continuousAt.continuousWithinAt

lemma compact_strip {r : ℝ} (hr : r < limit T.d) :
    IsCompact {z ∈ T.patch | ‖T.read z‖ ≤ r} := by
  have he : {z ∈ T.patch | ‖T.read z‖ ≤ r} =
      (fun p : E 1 × Sphere 1 => T.draw p.1 p.2) '' (Metric.closedBall 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz,hh⟩
      exact ⟨(T.read z,T.tube.base z),⟨mem_closedBall_zero_iff.mpr hh,mem_univ _⟩,T.draw_read hz⟩
    rintro ⟨⟨x,q⟩,hx,rfl⟩
    have hu := mem_closedBall_zero_iff.mp hx.1
    exact ⟨T.draw_mem _ _,by rw [T.read_draw (hu.trans_lt hr)]; exact hu⟩
  rw [he]
  exact ((isCompact_closedBall _ _).prod isCompact_univ).image_of_continuousOn
    (T.draw_continuous (fun _ h => (mem_closedBall_zero_iff.mp h).trans_lt hr))

end Stripe
end TwoLink.External.Morse.Cancellation
