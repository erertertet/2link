module

public import TwoLink.External.MorseMergeReady

/-!
# Bringing a first contact down to the chosen minimum
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse.Sort

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} {H : B.Height} {f g : B.X → ℝ} {x y : B.X}
  {V : Set B.X} {a b r : ℝ}

namespace Ready

variable (T : Ready H f x y)
include T

theorem step (hne : (gap H f x y).Nonempty) :
    ∃ (G : B.Height) (g : B.X → ℝ), G.events = H.events ∧ Ready G g x y ∧
      gap G g x y ⊂ gap H f x y := by
  obtain ⟨w,hw,hmax⟩ := Set.exists_max_image _ f (gap_finite H f x y) hne
  obtain ⟨h₁,h₂,h₃⟩ := hw
  have hadj : Adjacent H.events f w y :=
    ⟨h₁,T.last,h₃,fun z hz hl hu => hl.not_ge (hmax z ⟨hz,h₂.trans hl,hu⟩)⟩
  obtain ⟨p,hp,ha,hb,hu⟩ := T.view.isolate hadj
  obtain ⟨L⟩ := T.view.normal h₁
  obtain ⟨U⟩ := T.view.normal T.last
  have hi := Nat.pos_of_ne_zero (mt (minimum_iff L).mpr (T.clear w h₁ h₂ h₃))
  obtain ⟨r,⟨hr,hr'⟩,g,R,hlo,hsub⟩ := lower_past L U T.view.smooth hi (T.one U)
    h₃ hp (T.view.band ha hb) hu ha hb
  have hn (z : B.X) (hz : z ∈ H.events) (h : z ≠ y) : f z ≠ r := by
    intro he
    obtain rfl := (hu _ ⟨by linarith,by linarith⟩ (T.view.critical.mpr hz.2)).resolve_right h
    linarith
  obtain ⟨G,hg,he⟩ := T.view.change R ha hlo hn
  have hx : f x < r := by
    by_contra! ht
    have h := hu x ⟨hr.le.trans ht,by linarith⟩ (T.view.critical.mpr T.first.2)
    exact h.elim (fun h => h₂.ne (congrArg f h)) (fun h => T.lt.ne (congrArg f h))
  obtain ⟨T',hs⟩ := T.transfer hg he R hx (hr'.trans h₃) hsub
  refine ⟨G,g,he,T',hs,fun he' => ?_⟩
  have h : g w < g y := (he' (show w ∈ gap H f x y from ⟨h₁,h₂,h₃⟩)).2.2
  rw [R.value,(R.elsewhere w (T.view.critical.mpr h₁.2) (ne_of_apply_ne _ h₃.ne)).self_of_nhds]
    at h
  exact h.asymm hr'

theorem adjacent :
    ∃ (G : B.Height) (g : B.X → ℝ), G.events = H.events ∧ Ready G g x y ∧
      Adjacent G.events g x y := by
  classical
  let P (n : ℕ) := ∃ (G : B.Height) (g : B.X → ℝ), G.events = H.events ∧
    Ready G g x y ∧ (gap G g x y).ncard = n
  have h : ∃ n, P n := ⟨_,H,f,rfl,T,rfl⟩
  obtain ⟨G,g,he,T',hn⟩ := Nat.find_spec h
  refine ⟨G,g,he,T',T'.first,T'.last,T'.lt,fun z hz hl hu => ?_⟩
  obtain ⟨F,i,hF,TF,hs⟩ := T'.step ⟨z,hz,hl,hu⟩
  exact Nat.find_min h ((ncard_lt_ncard hs (gap_finite _ _ _ _)).trans_eq hn)
    ⟨F,i,hF.trans he,TF,rfl⟩

end Ready

end TwoLink.External.Morse.Merge
