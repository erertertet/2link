module

public import TwoLink.External.MorseCancelSpanSeam

/-!
# Reading the two stripes in the actual Morse coordinates

On the level faces the tube uses an unbounded signed parameter.
Undo the compression to recover the physical normal coordinate.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Stage

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold Hyperbola SurgerySpace Cancellation

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ}
  {A : Stage f 1 2} {D : Stage f 2 1}
  {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
  (P : Passage A.B D.A L R)
  (S : Span (f A.x) A.d (f D.x) D.d) (S' : Span (1-f D.x) D.d (1-f A.x) A.d)
  {δ : ℝ} {g : SquarePlane → D.A.Space}

lemma exit_patch (z : A.B.Space) :
    P.e z ∈ (A.exitStripe P).patch ↔ A.B.incl z ∉ A.N.exterior A.d := by
  constructor
  · rintro ⟨q,hq⟩
    have h : A.crossing.upper.param (cylinder q) = z := P.e.injective hq
    rw [← h]
    exact A.crossing.upper.param_in _
  intro h
  obtain ⟨q,hq⟩ := cylinder.surjective (A.crossing.upper.inverse z)
  refine ⟨q,?_⟩
  change P.e (A.crossing.upper.param (cylinder q)) = _
  change cylinder q = _ at hq
  rw [hq,A.crossing.upper.param_inverse h]

lemma entry_patch (z : D.A.Space) :
    z ∈ D.entryStripe.patch ↔ D.A.incl z ∉ D.N.exterior D.d := by
  constructor
  · rintro ⟨q,rfl⟩
    exact D.crossing.lower.param_in (cylinder q)
  intro h
  obtain ⟨q,hq⟩ := cylinder.surjective (D.crossing.lower.inverse z)
  refine ⟨q,?_⟩
  change D.crossing.lower.param (cylinder q) = _
  change cylinder q = _ at hq
  rw [hq,D.crossing.lower.param_inverse h]

lemma exit_box {z : A.B.Space} (h : P.e z ∈ (A.exitStripe P).patch) :
    A.B.incl z ∈ A.box := by
  obtain ⟨hs,hw⟩ := A.outside.mp ((exit_patch P z).mp h)
  refine A.in_box hs ?_ hw.le
  rw [A.B.height,add_sub_cancel_left,abs_of_pos A.positive]
  linarith [A.positive]

lemma entry_box {z : D.A.Space} (h : z ∈ D.entryStripe.patch) :
    D.A.incl z ∈ D.box := by
  obtain ⟨hs,hw⟩ := D.outside.mp ((entry_patch z).mp h)
  refine D.in_box hs ?_ hw.le
  rw [D.A.height,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos D.positive]
  linarith [D.positive]

lemma exit_draw {z : A.B.Space} (h : P.e z ∈ (A.exitStripe P).patch) :
    (A.exitStripe P).draw (A.chart (A.B.incl z)).1 (unit (A.chart (A.B.incl z)).2) = P.e z := by
  have hh := A.crossing.upper.param_inverse ((exit_patch P z).mp h)
  rw [Face.inverse,readCap,A.upper_read,Prod.fst_swap,Prod.snd_swap] at hh
  change P.e (A.crossing.upper.param (unit (A.chart (A.B.incl z)).2,
    cylinderLine (cylinderLine.symm ((compress 0 A.d).symm (A.chart (A.B.incl z)).1)))) = _
  rw [cylinderLine.apply_symm_apply,hh]

lemma entry_draw {z : D.A.Space} (h : z ∈ D.entryStripe.patch) :
    D.entryStripe.draw (D.chart (D.A.incl z)).2 (unit (D.chart (D.A.incl z)).1) = z := by
  have hh := D.crossing.lower.param_inverse ((entry_patch z).mp h)
  rw [Face.inverse,readCap,D.lower_read] at hh
  change D.crossing.lower.param (unit (D.chart (D.A.incl z)).1,
    cylinderLine (cylinderLine.symm ((compress 0 D.d).symm (D.chart (D.A.incl z)).2))) = _
  rw [cylinderLine.apply_symm_apply,hh]

omit [IsManifold (𝓡 3) ∞ X] in
lemma exit_size {z : A.B.Space} (h : A.B.incl z ∈ A.chart.source) :
    ‖(A.chart (A.B.incl z)).2‖^2 = ‖(A.chart (A.B.incl z)).1‖^2 + A.d := by
  have hh := A.chart_height h
  rw [height,A.B.height] at hh
  linarith

omit [IsManifold (𝓡 3) ∞ X] in
lemma entry_size {z : D.A.Space} (h : D.A.incl z ∈ D.chart.source) :
    ‖(D.chart (D.A.incl z)).1‖^2 = ‖(D.chart (D.A.incl z)).2‖^2 + D.d := by
  have hh := D.chart_height h
  rw [height,D.A.height] at hh
  linarith

lemma exit_limit {z : A.B.Space} (h : A.B.incl z ∈ A.chart.source) :
    P.e z ∈ (A.exitStripe P).patch ↔ ‖(A.chart (A.B.incl z)).1‖ < limit A.d := by
  rw [exit_patch,A.outside,and_iff_right h,limit_iff A.positive (norm_nonneg _),width,exit_size h]
  rw [mul_comm]

lemma entry_limit {z : D.A.Space} (h : D.A.incl z ∈ D.chart.source) :
    z ∈ D.entryStripe.patch ↔ ‖(D.chart (D.A.incl z)).2‖ < limit D.d := by
  rw [entry_patch,D.outside,and_iff_right h,limit_iff D.positive (norm_nonneg _),width,entry_size h]

end TwoLink.External.Morse.Stage
