module

public import TwoLink.External.BandStage
public import TwoLink.External.MorseStageCurve

/-!
# The two marked circles in the ambient three-manifold
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open Set Function Filter Manifold Hyperbola SurgerySpace
open scoped Topology Manifold ContDiff Real

lemma cap_center (d : ℝ) (u : Sphere 1) :
    cap d (u,(0:E (0+1))) = (√d • u.val,0) := by
  simp [cap,compress,OpenPartialHomeomorph.univBall_apply_zero]

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [TopologicalSpace Y] [ChartedSpace (E 3) Y] {f : X → ℝ} {g : Y → ℝ}
  {U : Set ℝ}

namespace Stage

variable [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y]
  (A : Stage f 1 2) (D : Stage f 2 1)

def waist (u : Sphere 1) : X := A.B.incl (A.beltCurve.core u)

def footCircle (u : Sphere 1) : X := D.A.incl (D.attachCurve.core u)

lemma waist_coord (u : Sphere 1) : A.waist u = A.chart.symm (0,√A.d • u.val) := by
  change A.B.incl ((curve A.belt).map (u,0)) = _
  rw [curve_core]
  change A.crossing.upper.draw (cap A.d (u,(0:E (0+1)))) = _
  rw [A.upper_draw,cap_center]
  rfl

lemma foot_coord (u : Sphere 1) : D.footCircle u = D.chart.symm (√D.d • u.val,0) := by
  change D.A.incl ((curve D.attach).map (u,0)) = _
  rw [curve_core]
  change D.crossing.lower.draw (cap D.d (u,(0:E (0+1)))) = _
  rw [D.lower_draw,cap_center]

lemma waist_height (u : Sphere 1) : f (A.waist u) = f A.x + A.d := A.B.height _

lemma foot_height' (u : Sphere 1) : f (D.footCircle u) = f D.x - D.d := D.A.height _

lemma waist_time (u : Sphere 1) (G : Band 2 f g U) {A' : Stage g 1 2}
    (hd : A'.d = A.d) (he : A'.chart = G.e.symm.trans A.chart) :
    A'.waist u = G.e (A.waist u) := by
  rw [waist_coord,waist_coord,he,hd]
  rfl

lemma foot_time (u : Sphere 1) (G : Band 2 f g U) {D' : Stage g 2 1}
    (hd : D'.d = D.d) (he : D'.chart = G.e.symm.trans D.chart) :
    D'.footCircle u = G.e (D.footCircle u) := by
  rw [foot_coord,foot_coord,he,hd]
  rfl

end Stage

namespace Stage.Consecutive

variable {A : Stage f 1 2} {D : Stage f 2 1} (h : A.Consecutive D)

include h

lemma alone_left : ∀ z, f z ∈ Icc (f A.x-A.d) (f A.x+A.d) → Critical 3 f z → z = A.x := by
  intro z hz hc
  refine (h.only z ⟨hz.1,by linarith [hz.2,h.gap,D.positive]⟩ hc).resolve_right ?_
  rintro rfl
  linarith [hz.2,h.gap,D.positive]

lemma alone_right : ∀ z, f z ∈ Icc (f D.x-D.d) (f D.x+D.d) → Critical 3 f z → z = D.x := by
  intro z hz hc
  refine (h.only z ⟨by linarith [hz.1,h.gap,A.positive],hz.2⟩ hc).resolve_left ?_
  rintro rfl
  linarith [hz.1,h.gap,A.positive]

end Stage.Consecutive
end TwoLink.External.Morse
