module

public import TwoLink.External.CurveTurn

/-!
# Reading off transverse intersections from parametrized pieces
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T U Z : Tube X} {b : Sphere 1} {W : Window} {L w e : ℝ}
  {R : ℝ × ℝ → X} {r t : ℝ} {γ f g : ℝ → X} {I J : Set ℝ}

def Piece (T U : Tube X) (I : Set ℝ) (f : ℝ → X) :=
  ∀ t ∈ T.hits I f, f t ∈ U.trace ∧ T.TransverseAt U (f t)

lemma Simple.piece (hd : T.Simple I f) (hT : T.Smooth) (hU : U.Smooth)
    (a : Sphere 1) {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (he : ∀ t ∈ T.hits I f, f =ᶠ[𝓝 t] U.round a ∘ s) : T.Piece U I f := by
  intro t ht
  have h := he t ht
  have hp : U.core (rotate (s t) a) ∈ T.trace := by
    change (U.round a ∘ s) t ∈ T.trace;rw [← h.eq_of_nhds];exact ht.2
  have h₁ := hd t ht
  rw [(h.fun_comp T.scalar).deriv_eq] at h₁
  rw [h.eq_of_nhds]
  exact ⟨U.core_mem _,((transverse_param hT hU (hs t) hp).mp h₁).1⟩

lemma Piece.combine (hf : T.Piece U I f) (hg : T.Piece U J g)
    (hc : ∀ x ∈ T.trace ∩ U.trace, (∃ t ∈ I, f t = x) ∨ (∃ t ∈ J, g t = x)) :
    T.Transverse U ∧ T.trace ∩ U.trace = f '' (T.hits I f) ∪ g '' (T.hits J g) := by
  constructor
  · intro x hx
    rcases hc x hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact (hf t ⟨ht,hx.1⟩).2
    exact (hg t ⟨ht,hx.1⟩).2
  ext x
  constructor
  · intro hx
    rcases hc x hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact Or.inl ⟨t,⟨ht,hx.1⟩,rfl⟩
    exact Or.inr ⟨t,⟨ht,hx.1⟩,rfl⟩
  rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact ⟨ht.2,(hf t ht).1⟩
  exact ⟨ht.2,(hg t ht).1⟩

namespace Wrap

variable (h : U.Wrap Z b W L w R e e) (ha : Layout T U b W L w R γ)
  (hs : T.margin U b W L R e)
include h

lemma crossing_formula {p : ℝ} (hp : |p| < 2) :
    leaf (U.crossing b W) e p = Z.round b ((e*p)/L) := by
  have he : |e*p| < 2*e := by
    rw [abs_mul,abs_of_pos h.pos,mul_comm]
    exact mul_lt_mul_of_pos_right hp h.pos
  rw [round,h.core_center he,mul_div_cancel_left₀ _ h.pos.ne']
  rfl

lemma reps (a : Sphere 1) : ∃ t ∈ Ico (-e) (L-e), rotate (t/L) b = a := by
  obtain ⟨r,⟨hl,hu⟩,he⟩ := rotate_rep b a
  let t := r * L
  have h₀ : rotate (t/L) b = a := by rw [show t/L = r from mul_div_cancel_right₀ _ h.period.ne',he]
  have h₁ : 0 ≤ t := mul_nonneg hl h.period.le
  have h₂ : t < L := mul_lt_of_lt_one_left h.period hu
  rcases lt_or_ge t (L-e) with ht|ht
  · exact ⟨t,⟨by linarith [h.pos],ht⟩,h₀⟩
  refine ⟨t-L,⟨by linarith,by linarith [h.pos,h.long]⟩,?_⟩
  exact (rotate_eq_iff.mpr ⟨-1,by rw [sub_div,div_self h.period.ne'];norm_num;ring⟩).trans h₀

include ha hs in
theorem core_pieces (hc : T.Simple (Icc (-1) 1) (leaf (U.crossing b W) e))
    (hd : T.Simple (Icc 0 L) γ) :
    T.Transverse Z ∧ T.trace ∩ Z.trace =
      leaf (U.crossing b W) e '' T.hits (Icc (-1) 1) (leaf (U.crossing b W) e) ∪
      γ '' T.hits (Icc 0 L) γ := by
  have h₁ : T.Piece Z (Icc (-1) 1) (leaf (U.crossing b W) e) := by
    apply hc.piece ha.first h.smooth b (s := fun u => e*u/L) (by fun_prop)
    intro t ht
    have ht' : |t| < 2 := abs_lt.mpr ⟨by linarith [ht.1.1],by linarith [ht.1.2]⟩
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht')] with u hu
    exact h.crossing_formula hu
  have h₂ : T.Piece Z (Icc 0 L) γ := by
    apply hd.piece ha.first h.smooth b (s := fun t => t/L) (by fun_prop)
    intro t ht
    obtain ⟨r,hr,he⟩ := W.time_surj L ht.1
    have hm := (hs r hr 0 ⟨le_rfl,zero_le_one⟩).1
    rw [he,ha.along _ ht.1] at hm
    have hl : e < t := lt_of_not_ge (fun h' => (hm (Or.inl h')).1 ht.2)
    have hu : t < L-e := lt_of_not_ge (fun h' => (hm (Or.inr h')).1 ht.2)
    filter_upwards [Ioo_mem_nhds hl hu] with u hb
    exact (ha.along _ (h.time (z := (u,0)) hb)).symm.trans (h.core_side hb.1 hb.2).symm
  apply h₁.combine h₂
  rintro x ⟨_,a,rfl⟩
  obtain ⟨t,⟨hl,hu⟩,rfl⟩ := h.reps a
  rcases le_or_gt t e with ht|ht
  · have hp : t/e ∈ Icc (-1:ℝ) 1 :=
      ⟨(le_div_iff₀ h.pos).mpr (by linarith),(div_le_one h.pos).mpr ht⟩
    refine Or.inl ⟨t/e,hp,?_⟩
    rw [h.crossing_formula (abs_lt.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩),
      mul_div_cancel₀ _ h.pos.ne']
    rfl
  · have hp := h.time (z := (t,0)) ⟨ht,hu⟩
    exact Or.inr ⟨t,hp,(ha.along t hp).symm.trans (h.core_side ht hu).symm⟩


include ha hs in
theorem turn_pieces [T2Space X] (hd : T.Simple (Icc 0 W.d) (leaf (returnArc W L R) e)) :
    T.Transverse (U.push h.turn) ∧ T.trace ∩ (U.push h.turn).trace =
      U.round b '' T.hits (Ioo W.d 1) (U.round b) ∪
      leaf (returnArc W L R) e '' T.hits (Icc 0 W.d) (leaf (returnArc W L R) e) := by
  have hu := ha.second.push h.turn
  have he (r : ℝ) (hr : r ∈ Ioo W.d 1) :
      U.round b r = (U.push h.turn).round b r := (h.turn_away hr).symm
  have h₁ : T.Piece (U.push h.turn) (Ioo W.d 1) (U.round b) := by
    apply Simple.piece _ ha.first hu b (s := id) differentiable_id
    · intro r hr
      filter_upwards [isOpen_Ioo.mem_nhds hr.1] with s hs
      exact he s hs
    intro r hr
    exact (transverse_iff ha.first ha.second (a := b) (r := r) hr.2).mp
      (ha.transverse _ ⟨hr.2,U.core_mem _⟩)
  have h₂ : T.Piece (U.push h.turn) (Icc 0 W.d) (leaf (returnArc W L R) e) := by
    apply hd.piece ha.first hu b (s := id) differentiable_id
    intro r hr
    have hm := (hs r hr.1 0 ⟨le_rfl,zero_le_one⟩).1
    have ht : W.time L r ∈ Ioo e (L-e) := by
      exact ⟨lt_of_not_ge (fun h' => (hm (Or.inl h')).2 hr.2),
        lt_of_not_ge (fun h' => (hm (Or.inr h')).2 hr.2)⟩
    have hl : 0 < r := hr.1.1.lt_of_ne (fun he => by
      have hp := ht.2;rw [← he,W.time_zero] at hp;linarith [h.pos])
    have hu : r < W.d := hr.1.2.lt_of_ne (fun he => by
      have hp := ht.1;rw [he,W.time_end] at hp;linarith [h.pos])
    filter_upwards [Ioo_mem_nhds hl hu,(W.time_smooth L).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ht)] with s h₁ h₂
    exact (h.turn_side (Ioo_subset_Icc_self h₁) h₂).symm
  apply h₁.combine h₂
  rintro x ⟨hx,a,rfl⟩
  obtain ⟨r,⟨hl,hr⟩,rfl⟩ := rotate_rep b a
  rcases le_or_gt r W.d with h'|h'
  · have hr' : r ∈ Icc 0 W.d := ⟨hl,h'⟩
    exact Or.inr ⟨r,hr',(h.turn_side hr' (h.turn_neck hs hr' hx)).symm⟩
  exact Or.inl ⟨r,⟨h',hr⟩,he _ ⟨h',hr⟩⟩

end Wrap
end TwoLink.External.Curve.Tube
