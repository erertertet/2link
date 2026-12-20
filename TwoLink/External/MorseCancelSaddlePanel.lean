module

public import TwoLink.External.MorseCancelSaddleSlope

/-!
# Regular panels for both indices of a cancelling pair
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

variable [T2Space X] (A : Stage f 1 2) (D : Stage f 2 1)
  {δ : ℝ} {y : X}

omit [IsManifold (𝓡 3) ∞ X] in
lemma saddle_start_unchanged (F : Saddle (f A.x) A.d (f D.x) D.d δ)
    (hy : f y = f A.x-A.d) : A.alter F.model =ᶠ[𝓝 y] f := by
  by_cases hb : y ∈ A.box
  · have hs := A.box_source hb
    have hh := A.chart_height hs
    rw [hy,height] at hh
    have ht : 2*δ < ‖(A.chart y).1‖^2 := by
      linarith [F.size,F.pos,sq_nonneg ‖(A.chart y).2‖]
    filter_upwards [A.chart.open_source.eventually_mem hs,
      (A.chart_smooth hs).continuousAt.eventually (F.model_germ ht)] with z hz he
    rw [alter,ite_eq_left hz,he,Saddle.old,A.chart_height hz,add_sub_cancel]
  exact A.alter_off _ hb
    (by rw [hy,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos A.positive])
    (fun _ => F.off_box)

theorem saddle_start (F : Saddle (f A.x) A.d (f D.x) D.d δ)
    (hr : ∀ y, f y ∈ Icc (f A.x-A.d) (f A.x+A.d) → Critical 3 f y → y = A.x) :
    ∃ K : Panel f (f A.x-A.d) (f A.x+A.d) (f A.x-A.d) (f D.x+D.d),
      K.g = A.alter F.model ∧ ∀ z, f z = f A.x-A.d → K.g =ᶠ[𝓝 z] f := by
  obtain ⟨K,hK⟩ := A.panel F.model le_rfl (F.S.ab.trans F.S.bv).le hr
    (fun _ => F.off_box)
    (fun _ hz hh => ⟨F.model_smooth.contDiffAt,F.model_slope hz hh,F.model_range hz hh⟩)
  exact ⟨K,hK,fun _ h => by rw [hK]; exact A.saddle_start_unchanged D F h⟩

variable (F : Saddle (1-f D.x) D.d (1-f A.x) A.d δ)

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
lemma saddle_end_off {z : E 2 × E 1} (hh : |height z| ≤ 2*D.d) (hw : D.d^2 < width z) :
    1-F.model z.swap = f D.x+height z := by
  rw [F.off_box (by rw [Normal.swap_height,abs_neg]; exact hh)
    (by rw [Normal.swap_width]; exact hw),Normal.swap_height]
  ring

omit [IsManifold (𝓡 3) ∞ X] in
lemma saddle_end_unchanged (hy : f y = f D.x+D.d) :
    D.alter (fun z => 1-F.model z.swap) =ᶠ[𝓝 y] f := by
  by_cases hb : y ∈ D.box
  · have hs := D.box_source hb
    have hh := D.chart_height hs
    rw [hy,height] at hh
    have ht : 2*δ < ‖(D.chart y).swap.1‖^2 := by
      rw [Prod.fst_swap]
      linarith [F.size,F.pos,sq_nonneg ‖(D.chart y).1‖]
    have hc : ContinuousAt (fun z => (D.chart z).swap) y :=
      continuous_swap.continuousAt.comp (D.chart_smooth hs).continuousAt
    filter_upwards [D.chart.open_source.eventually_mem hs,hc.eventually (F.model_germ ht)]
      with z hz he
    rw [alter,ite_eq_left hz,he,Saddle.old,Normal.swap_height,D.chart_height hz]
    ring
  exact D.alter_off _ hb (by rw [hy,add_sub_cancel_left,abs_of_pos D.positive])
    (fun _ => saddle_end_off A D F)

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
lemma saddle_end_regular {z : E 2 × E 1} (hz : z ∈ block 2 1 D.d) (hh : |height z| ≤ D.d) :
    ContDiffAt ℝ ∞ (fun w : E 2 × E 1 => 1-F.model w.swap) z ∧
    AxisSlope (fun w : E 2 × E 1 => 1-F.model w.swap) z ∧
    1-F.model z.swap ∈ Icc (f A.x-A.d) (f D.x+D.d) := by
  have hs : ContDiff ℝ ∞ (Prod.swap : E 2 × E 1 → E 1 × E 2) :=
    contDiff_snd.prodMk contDiff_fst
  have hm : z.swap ∈ block 1 2 D.d := by
    exact ⟨by rw [Normal.swap_height,abs_neg]; exact hz.1,
      by rw [Normal.swap_width]; exact hz.2⟩
  have ht : |height z.swap| ≤ D.d := by rwa [Normal.swap_height,abs_neg]
  refine ⟨(contDiff_const.sub (F.model_smooth.comp hs)).contDiffAt,?_,?_⟩
  · obtain ⟨c,hc,hc',s,hn,hd⟩ := F.model_slope hm ht
    have hs' : ContDiff ℝ ∞ (Prod.swap : E 1 × E 2 → E 2 × E 1) :=
      contDiff_snd.prodMk contDiff_fst
    exact ⟨Prod.swap ∘ c,by rw [comp_apply,hc,Prod.swap_swap],hs'.contDiffAt.comp _ hc',
      -s,neg_ne_zero.mpr hn,hd.const_sub 1⟩
  obtain ⟨hl,hu⟩ := F.model_range hm ht
  constructor <;> linarith

theorem saddle_end
    (hr : ∀ y, f y ∈ Icc (f D.x-D.d) (f D.x+D.d) → Critical 3 f y → y = D.x) :
    ∃ K : Panel f (f D.x-D.d) (f D.x+D.d) (f A.x-A.d) (f D.x+D.d),
      K.g = D.alter (fun z => 1-F.model z.swap) ∧
      ∀ z, f z = f D.x+D.d → K.g =ᶠ[𝓝 z] f := by
  obtain ⟨K,hK⟩ := D.panel (fun z => 1-F.model z.swap)
    (by linarith [F.S.ab,A.positive]) le_rfl hr
    (fun _ => saddle_end_off A D F) (fun _ => saddle_end_regular A D F)
  exact ⟨K,hK,fun _ h => by rw [hK]; exact saddle_end_unchanged A D F h⟩

end Stage
end TwoLink.External.Morse
