module

public import TwoLink.External.MorseRimSeed
public import TwoLink.External.MorseRimSheet

/-!
# A relative Morse function on each compact meridian sheet

The critical set of a smooth defining function is separated from
the boundary. Perturb only below this gap. The function still cuts
out exactly the compact domain, with the same boundary parameter.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

namespace FibreBody

variable {B : FibreBody}

namespace Seed

variable (F : B.Seed)

lemma boundary {x : B.X} (hx : x ∈ frontier B.K) : F.f x = 1 := by
  rw [B.boundary] at hx
  obtain ⟨y,rfl⟩ := hx
  exact (F.rim.self_of_nhds y).trans (sub_zero _)

lemma critical_interior {x : B.X} (hx : x ∈ Morse.points 3 F.f B.K) : x ∈ interior B.K := by
  by_contra hn
  exact rim_regular F.smooth F.rim ⟨subset_closure hx.1,hn⟩ hx.2

lemma gap : ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
    Morse.points 3 F.f B.K ⊆ {x | F.f x < 1-δ} := by
  have hk : IsCompact (Morse.points 3 F.f B.K) :=
    B.compact.inter_right (Morse.critical_closed F.smooth)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Morse.points 3 F.f B.K, F.f x < 1-t := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact (isOpen_lt (F.smooth.continuous.comp continuous_snd)
      (continuous_const.sub continuous_fst)).eventually_mem
      (show F.f x < 1-(0:ℝ) by rw [sub_zero]; exact F.inner _ (F.critical_interior hx))
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp (hs.and (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  have hp := half_pos hr
  have ht : r/2 ∈ ball (0:ℝ) r :=
    mem_ball_zero_iff.mpr (by rw [Real.norm_of_nonneg hp.le];exact half_lt_self hr)
  exact ⟨r/2,hp,(ha ht).2,fun x hx => (ha ht).1 x hx⟩

include F in
theorem height : Nonempty B.Height := by
  obtain ⟨δ,hδ,hb,hs⟩ := F.gap
  let U := {x | F.f x < 1-δ}
  have ho : IsOpen U := isOpen_lt F.smooth.continuous continuous_const
  obtain ⟨g,hg,he,hc,hm,hfin,hi⟩ := Morse.relative F.smooth B.compact ho hs hδ
  have hfix {x : B.X} (hx : 1-δ ≤ F.f x) : g x = F.f x :=
    (he x (not_lt.mpr hx)).self_of_nhds
  have h₁ {x : B.X} (hx : x ∈ frontier B.K) : g x = 1 := by
    rw [hfix (by rw [F.boundary hx];linarith),F.boundary hx]
  have h₂ {x : B.X} (hx : x ∉ B.K) : 1 < g x := by
    have ht := F.outer _ hx
    rwa [hfix (by linarith)]
  have h₃ {x : B.X} (hx : x ∈ interior B.K) : g x < 1 := by
    rcases lt_or_ge (F.f x) (1-δ) with h|h
    · linarith [(abs_lt.mp (hc x (interior_subset hx))).2]
    rw [hfix h]
    exact F.inner _ hx
  have mem (x : B.X) : x ∈ B.K ↔ g x ≤ 1 := by
    constructor
    · intro hx
      by_cases hu : x ∈ interior B.K
      · exact (h₃ hu).le
      exact (h₁ ⟨subset_closure hx,hu⟩).le
    intro hx
    by_contra hu
    exact hx.not_gt (h₂ hu)
  refine ⟨⟨g,hg,?_,mem,?_,?_,hm,hfin,hi⟩⟩
  · intro x
    by_cases hx : x ∈ B.K
    · linarith [F.bound x,(abs_lt.mp (hc x hx)).1]
    exact zero_lt_one.trans (h₂ hx)
  · intro x
    refine ⟨fun hx => h₃ hx,fun hx => ?_⟩
    by_contra hu
    exact (h₁ ⟨subset_closure ((mem x).mpr hx.le),hu⟩).not_lt hx
  filter_upwards [F.rim,gt_mem_nhds hδ] with t ht ht' x
  exact (hfix (by rw [ht];linarith)).trans (ht x)

end Seed

theorem Collar.height (C : B.Collar) : Nonempty B.Height := C.seed.some.height

end FibreBody

namespace Meridian.Trace.State.Sheet

theorem height {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
    {B : FibreBody} (A : S.Sheet i B) : Nonempty B.Height := A.collar.some.height

end Meridian.Trace.State.Sheet
end TwoLink.External
