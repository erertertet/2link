module

public import TwoLink.External.MorseCancelLowSlope
public import TwoLink.External.MorseCancelGlow

/-!
# Regularity on the full lower stage and its incoming collar
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable (A : Stage f 0 3) {v : ℝ}
  (W : Window (f A.x-A.d) (f A.x+A.d) b v) (J : Ramp (f A.x) (f A.x+A.d))
  {q : Sphere 2} {g : Sphere 2 → ℝ}

omit [IsManifold (𝓡 3) ∞ X] in
lemma minimum_width (z : E 0 × E 3) : width z = 0 := by
  simp [width,show z.1 = 0 from Subsingleton.elim _ _]

omit [IsManifold (𝓡 3) ∞ X] in
lemma minimum_height (z : E 0 × E 3) : height z = ‖z.2‖^2 := by
  simp [height,show z.1 = 0 from Subsingleton.elim _ _]

omit [IsManifold (𝓡 3) ∞ X] in
lemma minimum_end [T2Space X] (m : E 0 × E 3 → ℝ) {y : X}
    (hy : f y = f A.x-A.d) : A.alter m =ᶠ[𝓝 y] f := by
  apply A.alter_off
  · intro hh
    have hh' := A.chart_height (A.box_source hh)
    rw [minimum_height,hy] at hh'
    linarith [A.positive,sq_nonneg ‖(A.chart y).2‖]
  · rw [hy,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos A.positive]
  intro z _ hw
  rw [minimum_width] at hw
  exact ((sq_nonneg _).not_gt hw).elim

omit [IsManifold (𝓡 3) ∞ X] in
lemma minimum_home {z : A.B.Space} : z ∈ A.home ↔ A.B.incl z ∈ A.box := by
  rw [A.home_iff,A.outside,minimum_width,and_iff_left (sq_pos_of_pos A.positive)]
  exact ⟨fun h => A.in_box h (by
    rw [A.B.height,add_sub_cancel_left,abs_of_pos A.positive]
    linarith [A.positive])
    (by rw [minimum_width]; exact sq_nonneg _),fun h => A.box_source h⟩

theorem low_panel [T2Space X] (H : Angular q g)
    (hr : ∀ y, f y ∈ Icc (f A.x-A.d) (f A.x+A.d) → Critical 3 f y → y = A.x) :
    ∃ K : Panel f (f A.x-A.d) (f A.x+A.d) (f A.x-A.d) v,
      K.g = A.alter (W.under J q g ∘ Prod.snd) ∧
        ∀ z, f z = f A.x-A.d → K.g =ᶠ[𝓝 z] f := by
  obtain ⟨K,hK⟩ := A.panel (W.under J q g ∘ Prod.snd) le_rfl (W.ab.trans W.bv).le hr
    (fun z _ hw => by rw [minimum_width] at hw; exact ((sq_nonneg _).not_gt hw).elim)
    (fun z _ hh => by
      rw [minimum_height,abs_of_nonneg (sq_nonneg _)] at hh
      refine ⟨((W.under_smooth J H).comp contDiff_snd).contDiffAt,?_,W.under_range J H hh⟩
      obtain ⟨c,hc,hs,t,ht,hd⟩ := W.under_slope J H hh
      exact ⟨fun r => (z.1,c r),Prod.ext rfl hc,contDiffAt_const.prodMk hs,t,ht,hd⟩)
  exact ⟨K,hK,fun _ h => by rw [hK]; exact A.minimum_end _ h⟩

end Stage
end TwoLink.External.Morse
