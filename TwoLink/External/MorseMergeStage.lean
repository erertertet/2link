module

public import TwoLink.External.MorseMergeFeet
public import TwoLink.External.MorseCancelData

/-!
# The feet of the attaching tube on opposite sides

First contact gives one foot on each side. The two center lines of
a one-handle are all its feet and passage below the critical height
preserves their sides, independently of the end shifts.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Metric Filter Manifold Hyperbola

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X] {f : X → ℝ}
  {V : Set X} {k l : ℕ}

private lemma drawn (D : Stage f k l) (h : Sides f V D.x) :
    ∃ u v : E k, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      D.crossing.lower.draw (Real.sqrt D.d • u,0) ∈ V ∧
      D.crossing.lower.draw (Real.sqrt D.d • v,0) ∉ V := by
  rcases D with ⟨y,N,rfl,rfl,d,A,B,P⟩
  exact h.two_feet N P.fits

private lemma antipodal (u v : Sphere 0) (h : u ≠ v) : u.val 0 = -v.val 0 := by
  have he (a : Sphere 0) : (a.val 0)^2 = 1 := by
    have h₁ : ‖a.val‖^2 = 1 := by rw [norm_eq_of_mem_sphere a];norm_num
    revert h₁
    generalize a.val = z
    simp [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((he u).trans (he v).symm)).resolve_left (by
    intro hh
    apply h
    ext i
    fin_cases i
    exact hh)

variable [IsManifold (𝓡 3) ∞ X]

private lemma center (D : Stage f 1 2) (u : Sphere 0) :
    D.A.incl (D.crossing.lower.tube.map (u,0)) =
      D.crossing.lower.draw (Real.sqrt D.d • u.val,0) := by
  change D.crossing.lower.draw (cap D.d (u,0)) = _
  simp [cap,compress,OpenPartialHomeomorph.univBall_apply_zero]

lemma Sides.one_center (D : Stage f 1 2) (h : Sides f V D.x) :
    ∃! u : Sphere 0, D.A.incl (D.crossing.lower.tube.map (u,0)) ∈ V := by
  simp_rw [center]
  obtain ⟨u,v,hu,hv,hl,hr⟩ := drawn D h
  let a : Sphere 0 := ⟨u,by simpa using hu⟩
  let b : Sphere 0 := ⟨v,by simpa using hv⟩
  have hn (w : Sphere 0) (hw : D.crossing.lower.draw (Real.sqrt D.d • w.val,0) ∈ V) :
      w ≠ b := by rintro rfl;exact hr hw
  refine ⟨a,hl,fun w hw => ?_⟩
  ext i
  fin_cases i
  exact (antipodal w b (hn w hw)).trans (antipodal a b (hn a hl)).symm

lemma Sides.passage {a b : ℝ} {y : X} (h : Sides f V y)
    {A : Level 2 f a} {B : Level 2 f b}
    {L : EndShift 3 f a} {R : EndShift 3 f b}
    (P : Passage A B L R) (hb : b < f y) (u : B.Space) :
    A.incl (P.e.symm u) ∈ V ↔ B.incl u ∈ V := by
  let g (t : ℝ) := P.go (P.e.symm u,t)
  have hc : ContinuousOn g (Icc a b) := fun t ht =>
    ((P.go_smooth (P.e.symm u) ht).continuousAt.comp
      (f := fun s => (P.e.symm u,s)) (continuous_const.prodMk continuous_id).continuousAt
        ).continuousWithinAt
  refine h.reaches (isPreconnected_Icc.image _ hc) ?_
    ⟨a,left_mem_Icc.mpr P.ab.le,P.start_eq _⟩
    ⟨b,right_mem_Icc.mpr P.ab.le,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (P.go_height _ ht).trans_lt (ht.2.trans_lt hb)
  dsimp [g]
  rw [P.finish_eq,P.e.apply_symm_apply]

end TwoLink.External.Morse.Merge
