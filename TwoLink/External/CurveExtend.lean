module

public import TwoLink.External.CurveExit

/-!
# Joining an embedded ray to a prescribed side of a tube

The earlier part of the incoming ray stays fixed. The rounded tail
lies in the chosen rectangle and reaches the core on a straight normal
line. Strict increase of height excludes collisions with the earlier
part as well as collisions within the tail.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Filter Topology Function Metric Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X]
  {b : Sphere 1} {γ : ℝ → X} {T : Tube X} {d r s c e : ℝ} {V : Set X}

namespace Clear

variable (h : T.Clear γ b d r c e)

include h

lemma finish_gt (hce : c < e) : e < T.finish γ c e := by
  unfold finish
  linarith [h.high e (right_mem_Icc.mpr hce.le)]

lemma middle (hce : c < e) {t : ℝ} (ht : t ∈ Icc c e) :
    T.rounded γ c e t ∈ T.map '' (ball b d ×ˢ Ioo (-r) 0) := by
  have hs := pause_mem hce ht.1
  have hr := rise_mem ht
  rw [rounded_after ht.1,tail]
  refine mem_image_of_mem _ ⟨h.base _ hs,?_,?_⟩
  · exact (h.low _ hs).trans_le (le_add_of_nonneg_right hr.1)
  · exact (add_le_add_right hr.2 _).trans_lt (h.high _ hs)

lemma late (hce : c < e) {t : ℝ} (ht : e ≤ t) :
    -r < t - T.finish γ c e := by
  unfold finish
  linarith [h.low e (right_mem_Icc.mpr hce.le)]

lemma inside (hce : c < e) {t : ℝ} (ht : t ∈ Ico c (T.finish γ c e)) :
    T.rounded γ c e t ∈ T.map '' (ball b d ×ˢ Ioo (-r) 0) := by
  rcases le_total t e with he|he
  · exact h.middle hce ⟨ht.1,he⟩
  rw [rounded_vertical hce he]
  exact mem_image_of_mem _ ⟨h.base e (right_mem_Icc.mpr hce.le),h.late hce he,sub_neg.mpr ht.2⟩

lemma closed (hce : c < e) {t : ℝ} (ht : t ∈ Icc c (T.finish γ c e)) :
    T.rounded γ c e t ∈ T.box b d r := by
  rcases ht.2.lt_or_eq with he|rfl
  · exact image_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      (h.inside hce ⟨ht.1,he⟩)
  rw [rounded_vertical hce (h.finish_gt hce).le]
  exact mem_image_of_mem _ ⟨ball_subset_closedBall (h.base e (right_mem_Icc.mpr hce.le)),
    (h.late hce (h.finish_gt hce).le).le,sub_nonpos.mpr le_rfl⟩

end Clear

variable [ChartedSpace (E 2) X]

lemma Exit.injective (h : T.Exit b γ c e) (hT : T.Smooth)
    (hc : T.Clear γ b d r c e) (hi : Injective γ) :
    InjOn (T.rounded γ c e) (Icc 0 (T.finish γ c e)) := by
  have ne {u v} (hu : u ∈ Ico 0 c) (hv : v ∈ Icc c (T.finish γ c e)) :
      T.rounded γ c e u ≠ T.rounded γ c e v := by
    rw [rounded_before hu.2]
    intro he
    have hbox := hc.closed h.lt hv
    rw [← he] at hbox
    have hle := h.higher hT hv.1
    rw [← he] at hle
    exact (hc.earlier _ hu hbox).not_ge hle
  intro u hu v hv he
  rcases lt_or_ge u c with h₁|h₁ <;> rcases lt_or_ge v c with h₂|h₂
  · rw [rounded_before h₁,rounded_before h₂] at he
    exact hi he
  · exact (ne ⟨hu.1,h₁⟩ ⟨h₂,hv.2⟩ he).elim
  · exact (ne ⟨hv.1,h₂⟩ ⟨h₁,hu.2⟩ he.symm).elim
  · exact (h.strict hT).injOn h₁ h₂ (congrArg (T.height b) he)

theorem extend [T2Space X] (hT : T.Smooth) (hd : 0 < d) (hr : 0 < r) (hr' : r < d^2)
    (hs : 0 < s) (hγ : ∀ t, RegularAt γ t) (hi : Injective γ)
    (h₀ : γ 0 ∉ T.box b d r) (h₁ : γ s = T.map (b,-r/4))
    (hV : V ⊆ T.traceᶜ) (hm : MapsTo γ (Ioc 0 s) V)
    (hb : MapsTo T.map (ball b d ×ˢ Ioo (-r) 0) V) :
    ∃ b' ∈ ball b d, ∃ L : ℝ, 0 < L ∧ ∃ η : ℝ → X,
      InjOn η (Icc 0 L) ∧ (∀ t, RegularAt η t) ∧ MapsTo η (Ioo 0 L) V ∧
      η =ᶠ[𝓝 0] γ ∧ ∀ᶠ t in 𝓝 L, η t = T.map (b',t-L) := by
  obtain ⟨c,hc,e,he,h⟩ := choose_exit hT hd hr hr' hs (fun t => (hγ t).1)
    h₀ h₁ (fun _ ht => hV (hm ht))
  have hg (t : ℝ) (ht : t < c) : T.rounded γ c e =ᶠ[𝓝 t] γ := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact rounded_before hu
  refine ⟨_,h.base e (right_mem_Icc.mpr he.lt.le),_,hc.1.trans (he.lt.trans (h.finish_gt he.lt)),
    _,he.injective hT h hi,?_,?_,hg _ hc.1,?_⟩
  · intro t
    rcases lt_or_ge t c with ht|ht
    · exact (hγ t).congr (hg _ ht)
    · exact he.regular_tail hT ht
  · intro t ht
    rcases lt_or_ge t c with ht'|ht'
    · rw [rounded_before ht']
      exact hm ⟨ht.1,ht'.le.trans hc.2⟩
    · exact hb.image_subset (h.inside he.lt ⟨ht',ht.2⟩)
  · filter_upwards [Ioi_mem_nhds (h.finish_gt he.lt)] with t ht
    exact rounded_vertical he.lt (le_of_lt ht)

end TwoLink.External.Curve.Tube
