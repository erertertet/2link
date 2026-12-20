module

public import TwoLink.External.MorseMergeView
public import TwoLink.External.MorseMergeLower
public import TwoLink.External.MorseMergeFeet

/-!
# Selecting a pair at the first contact of the highest minimum

The entire lower open sublevel serves as the marked set. Each
other minimum and every low boundary point lies in it. Before
the first contact there are no intervening minima, so a descending
one-handle can pass every intervening critical point.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse.Sort

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} {H : B.Height} {f g : B.X → ℝ} {x y : B.X}
  {V : Set B.X} {a b r : ℝ}

structure Ready (H : B.Height) (f : B.X → ℝ) (x y : B.X) : Prop where
  view : View H f
  first : x ∈ H.events
  last : y ∈ H.events
  minimum : IsLocalMin f x
  meet : ∃ V, Contact f B.K x y V
  clear : ∀ z ∈ H.events, f x < f z → f z < f y → ¬ IsLocalMin f z

theorem View.ready (h : View H f) (hc : IsPathConnected B.K)
    (hu : ∃ w ∈ H.events, IsLocalMin f w ∧ ∃ z ∈ B.K, f z < f w) :
    ∃ x y, Ready H f x y := by
  let _ := ChartedSpace.locallyCompactSpace (E 3) B.X
  let _ := ChartedSpace.locallyPathConnectedSpace (E 3) B.X
  obtain ⟨w,hw,hm,z,hz,hl⟩ := hu
  let S := {a ∈ H.events | IsLocalMin f a}
  obtain ⟨x,⟨hx,hx'⟩,hs⟩ := Set.exists_max_image S f (H.finite.subset
    (fun _ h' => h'.1)) ⟨w,hw,hm⟩
  obtain ⟨N⟩ := h.normal hx
  have ha := h.range hx
  have ht : (B.K ∩ below f (f x)).Nonempty := ⟨z,hz,hl.trans_le (hs w ⟨hw,hm⟩)⟩
  have hw' (u : B.X) (hu : u ∈ frontier B.K) : 1 ≤ f u ∨ u ∈ below f (f x) :=
    (h.wall hu).imp_right fun he => he.trans_lt ha.1
  have he (u : B.X) (hu : u ∈ B.K) (hm' : IsLocalMin f u) : u ∈ H.events :=
    ⟨hu,h.critical.mp (minimum_critical h.smooth hm')⟩
  have hd (u : B.X) (hu : u ∈ B.K) (hm' : IsLocalMin f u) : u = x ∨ u ∈ below f (f x) :=
    (hs u ⟨he u hu hm',hm'⟩).eq_or_lt.imp_left (h.distinct (he u hu hm') hx)
  have hp (u : B.X) (hl' : f x < f u) (hb : f u ≤ 1) (hm' : IsLocalMin f u) : False :=
    hl'.not_ge (hs _ ⟨he u (h.inside (ha.1.trans hl').le hb) hm',hm'⟩)
  obtain ⟨y,hy,V,C⟩ := contact h.smooth.continuous B.compact hc (H.critical_interior hx)
    (N.strict_min ((minimum_iff N).mp hx')) ht (fun _ h' => h') (fun _ => h.top) hw' hd hp
  exact ⟨x,y,h,hx,⟨hy,h.critical.mp (C.critical h.smooth)⟩,hx',⟨V,C⟩,
    fun _ hu hl' _ hm' => hl'.not_ge (hs _ ⟨hu,hm'⟩)⟩

def gap (H : B.Height) (f : B.X → ℝ) (x y : B.X) :=
  {z ∈ H.events | f x < f z ∧ f z < f y}

lemma gap_finite (H : B.Height) (f : B.X → ℝ) (x y : B.X) : (gap H f x y).Finite :=
  H.finite.subset fun _ hz => hz.1

namespace Ready

variable (T : Ready H f x y)
include T

lemma lt : f x < f y := T.meet.elim fun _ C => C.sub C.mem

lemma one (N : Normal 3 f y) : N.index = 1 := T.meet.elim fun _ C => C.index_one N

lemma transfer {G : B.Height} (h : View G g) (he : G.events = H.events)
    (R : Revalue 3 f g y r) (hr : f x < r) (hr' : r < f y)
    (hs : below g (g y) ⊆ below f (f y)) :
    Ready G g x y ∧ gap G g x y ⊆ gap H f x y := by
  have h₁ := T.view.critical.mpr T.first.2
  have hx := R.elsewhere _ h₁ (fun he' => T.lt.ne (congrArg f he'))
  have hsub (z : B.X) (hz : z ∈ gap G g x y) :
      z ∈ gap H f x y ∧ g =ᶠ[𝓝 z] f := by
    obtain ⟨hz,hl,hu⟩ := hz
    rw [he] at hz
    have hg := R.elsewhere z (T.view.critical.mpr hz.2)
      (fun he' => hu.ne (congrArg g he'))
    rw [hx.self_of_nhds,hg.self_of_nhds] at hl
    rw [hg.self_of_nhds,R.value] at hu
    exact ⟨⟨hz,hl,hu.trans hr'⟩,hg⟩
  refine ⟨⟨h,he.symm ▸ T.first,he.symm ▸ T.last,?_,?_,?_⟩,fun z hz => (hsub z hz).1⟩
  · filter_upwards [hx,T.minimum] with z h' h'' using hx.self_of_nhds.le.trans
      (h''.trans_eq h'.symm)
  · obtain ⟨V,C⟩ := T.meet
    exact ⟨_,C.lower R h₁ hr hs⟩
  intro z hz hl hu hm
  obtain ⟨⟨hz',hl',hu'⟩,hg⟩ := hsub z ⟨hz,hl,hu⟩
  apply T.clear _ hz' hl' hu'
  filter_upwards [hg,hm] with w h' h'' using hg.self_of_nhds.ge.trans (h''.trans_eq h')

end Ready

end TwoLink.External.Morse.Merge
