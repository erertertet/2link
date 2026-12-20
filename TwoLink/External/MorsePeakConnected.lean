module

public import TwoLink.External.MorsePeakLevel

/-!
# Connected levels on either side of a sorted Morse height

Induct up from the unique minimum through the one-handles, and
down from the spherical boundary through the two-handles. At the
meeting place, the belt circle and the attaching circle each have
connected complement.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {x y : B.X} {ι : B.X → ℕ}
  {a b c : ℝ} {k l : ℕ}

def earlier (H : B.Height) (c : ℝ) := {x ∈ H.events | H.f x < c}

def later (H : B.Height) (c : ℝ) := {x ∈ H.events | c < H.f x}

lemma earlier_finite (H : B.Height) (c : ℝ) : (H.earlier c).Finite :=
  H.finite.subset (fun _ h => h.1)

lemma later_finite (H : B.Height) (c : ℝ) : (H.later c).Finite :=
  H.finite.subset (fun _ h => h.1)

theorem Reduced.lower (hr : H.Reduced ι) {c : ℝ} (Y : Level 2 H.f c) (hc : c ≤ 1)
    (hi : ∀ z ∈ H.events, H.f z < c → ι z ≤ 1) : PreconnectedSpace Y.Space := by
  by_cases hn : (H.earlier c).Nonempty
  · obtain ⟨x,⟨hx,hxc⟩,hm⟩ := Set.exists_max_image _ H.f (H.earlier_finite c) hn
    rcases Nat.eq_zero_or_pos (ι x) with h₀|h₁
    · have he (z : B.X) (hz : z ∈ H.events) (hl : H.f z < c) : ι z = 0 := by
        have h := H.distinct hz hx ((hm z ⟨hz,hl⟩).antisymm (hr.global hx h₀ _))
        exact (congrArg ι h).trans h₀
      obtain ⟨e⟩ := hr.start Y hc hx h₀ hxc he
      let _ := simplyConnected_sphere (n := 2) le_rfl
      exact preconnected_image e inferInstance
    obtain ⟨N,hN⟩ := hr.indices _ hx
    have h := hi x hx hxc
    obtain ⟨A,hA,_,ha,_⟩ := place N hx (show N.index = 1 by omega)
      (show 3-N.index = 2 by omega) (H.pos x) hxc
    have ht : H.f A.x-A.d < H.f x := by rw [hA];linarith [A.positive]
    have hsub (z : B.X) (hz : z ∈ H.events) (hl : H.f z < H.f A.x-A.d) :
        ι z ≤ 1 := hi _ hz (hl.trans (ht.trans hxc))
    have hs : H.earlier (H.f A.x-A.d) ⊂ H.earlier c := by
      refine ⟨fun _ h => ⟨h.1,h.2.trans (ht.trans hxc)⟩,fun he => ?_⟩
      exact ht.asymm (he (show x ∈ H.earlier c from ⟨hx,hxc⟩)).2
    have hf := hr.lower A.A (ht.le.trans (hxc.le.trans hc)) hsub
    obtain ⟨e⟩ := between A.B Y ha.le hc (by
      intro z hz hl hu
      rw [hA] at hl
      linarith [hm z ⟨hz,hu⟩,A.positive])
    exact preconnected_image e (A.one_forward hf)
  obtain ⟨x,hx,hmin⟩ := H.exists_minimum
  have : IsEmpty Y.Space := ⟨fun z => hn ⟨x,hx,
    ((hmin _).trans_eq (Y.height z)).lt_of_ne (fun he => Y.regular x he hx.2)⟩⟩
  infer_instance
termination_by (H.earlier c).ncard
decreasing_by exact ncard_lt_ncard hs (H.earlier_finite c)

theorem Reduced.upper_level (hr : H.Reduced ι) {c : ℝ} (Y : Level 2 H.f c) (hc : c ≤ 1)
    (hi : ∀ z ∈ H.events, c < H.f z → ι z = 2) : PreconnectedSpace Y.Space := by
  by_cases hn : (H.later c).Nonempty
  · obtain ⟨x,⟨hx,hcx⟩,hm⟩ := Set.exists_min_image _ H.f (H.later_finite c) hn
    obtain ⟨N,hN⟩ := hr.indices _ hx
    have h := hN.trans (hi x hx hcx)
    obtain ⟨A,hA,ha,hb,_⟩ := place N hx h (show 3-N.index = 1 by omega) hcx (event_lt hx)
    have ht : H.f x < H.f A.x+A.d := by rw [hA];linarith [A.positive]
    have hsub (z : B.X) (hz : z ∈ H.events) (hu : H.f A.x+A.d < H.f z) :
        ι z = 2 := hi _ hz ((hcx.trans ht).trans hu)
    have hs : H.later (H.f A.x+A.d) ⊂ H.later c := by
      refine ⟨fun _ h => ⟨h.1,(hcx.trans ht).trans h.2⟩,fun he => ?_⟩
      exact ht.asymm (he (show x ∈ H.later c from ⟨hx,hcx⟩)).2
    have hf := hr.upper_level A.B hb.le hsub
    obtain ⟨e⟩ := between Y A.A ha.le (by linarith [A.positive]) (by
      intro z hz hl hu
      rw [hA] at hu
      linarith [hm z ⟨hz,hl⟩,A.positive])
    exact preconnected_image e.symm (A.two_backward hf)
  obtain ⟨e⟩ := between Y H.top hc le_rfl (fun z hz hl _ => hn ⟨z,hz,hl⟩)
  exact preconnected_image e.symm H.rim_connected
termination_by (H.later c).ncard
decreasing_by exact ncard_lt_ncard hs (H.later_finite c)


lemma Reduced.belt (hr : H.Reduced ι) (hs : H.Sorted ι)
    (A : Stage H.f 1 2) (he : A.x ∈ H.events) (hi : ι A.x = 1) :
    IsPreconnected A.beltCurve.traceᶜ := by
  apply A.belt_nonseparating
  have h := sub_lt_self (H.f A.x) A.positive
  refine hr.lower A.A (h.trans (event_lt he)).le ?_
  exact fun z hz hl => (hs z hz _ he (hl.trans h)).trans_eq hi

lemma Reduced.attach (hr : H.Reduced ι) (hs : H.Sorted ι)
    (D : Stage H.f 2 1) (he : D.x ∈ H.events) (hi : ι D.x = 2)
    (hu : H.f D.x+D.d ≤ 1) : IsPreconnected D.attachCurve.traceᶜ := by
  apply D.attach_nonseparating
  refine hr.upper_level D.B hu ?_
  intro z hz hl
  exact (hr.upper z hz).antisymm (hi.ge.trans (hs _ he z hz
    ((lt_add_of_pos_right _ D.positive).trans hl)))

theorem Reduced.nonseparating (hr : H.Reduced ι) (hs : H.Sorted ι)
    {A : Stage H.f 1 2} {D : Stage H.f 2 1} (h : A.Consecutive D)
    (hi : ι A.x = 1) (hj : ι D.x = 2) :
    IsPreconnected A.beltCurve.traceᶜ ∧ IsPreconnected D.attachCurve.traceᶜ :=
  ⟨hr.belt hs A ⟨(H.mem _).mpr (h.first.2.trans h.high.le),h.left⟩ hi,
   hr.attach hs D ⟨(H.mem _).mpr (h.last.2.trans h.high.le),h.right⟩ hj h.high.le⟩

end TwoLink.External.FibreBody.Height
