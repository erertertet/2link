module

public import TwoLink.External.MorseCancelCaps

/-!
# Cutoff and directional derivatives pulled back to the regular level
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

variable (A : Stage f 0 3) (D : Stage f 1 2) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  (p : Sphere 0) {z : A.B.Space} {w : E 2} {δ : ℝ}

open scoped Classical

def light (δ : ℝ) (z : A.B.Space) : ℝ :=
  if A.foot D e z ∈ D.chart.source then stop δ (A.disk D e z) else 0

lemma light_bound (δ : ℝ) (z : A.B.Space) : A.light D e δ z ∈ Icc 0 1 := by
  unfold light
  split
  · exact stop_bound _ _
  exact ⟨le_rfl,zero_le_one⟩

lemma light_eq (δ : ℝ) (h : A.foot D e z ∈ D.chart.source) :
    A.light D e δ =ᶠ[𝓝 z] stop δ ∘ A.disk D e :=
  ((A.foot_smooth D e z).continuousAt.eventually (D.chart.open_source.eventually_mem h)).mono
    (fun _ hy => ite_eq_left hy)

namespace Caps

variable {A : Stage f 0 3} {D : Stage f 1 2} {e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space}
  {p : Sphere 0} {z : A.B.Space} {w : E 2} {δ : ℝ}

variable (C : A.Caps D e p δ)
include C

lemma active (h : 0 < A.light D e δ z) :
    A.foot D e z ∈ D.box ∧ ‖A.disk D e z‖^2 ≤ 2*δ := by
  unfold light at h
  split at h
  · next hs =>
      have hw : ‖A.disk D e z‖^2 ≤ 2*δ := by
        by_contra! hh
        exact h.ne' (stop_far C.pos hh.le)
      exact ⟨A.foot_box D e hs C.small hw,hw⟩
  exact (lt_irrefl _ h).elim

lemma light_off [T2Space X] (h : A.foot D e z ∉ D.box) :
    A.light D e δ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(A.foot_smooth D e z).continuousAt.eventually
    (D.box_compact.isClosed.isOpen_compl.eventually_mem h)] with y hy
  exact le_antisymm (le_of_not_gt fun h' => hy (C.active h').1) (A.light_bound D e δ y).1

lemma light_smooth [T2Space X] : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (A.light D e δ) := by
  intro y
  by_cases h : A.foot D e y ∈ D.box
  · have hs := D.box_source h
    exact ((stop_smooth _ _).contDiffAt.contMDiffAt.comp y (A.disk_smooth D e hs)).congr_of_eventuallyEq
      (A.light_eq D e δ hs)
  exact contMDiffAt_const.congr_of_eventuallyEq (C.light_off h)

lemma split_side (h : 0 < A.light D e δ z) :
    (0 < axial p (A.side D e z) ∧ z ∈ A.home ∧ A.site D e p (A.disk D e z) = z) ∨
    (axial p (A.side D e z) < 0 ∧ z ∉ A.home) := by
  obtain ⟨hb,hw⟩ := C.active h
  have hs := D.box_source hb
  have he := A.site_disk D e hs (A.foot_small D e C.small hw)
  rcases side_split p (show A.side D e z ≠ 0 from D.bottom_mem hs (A.foot_height D e z)) with
    ⟨hp,hu⟩|⟨hp,hu⟩
  · rw [hu] at he
    exact .inl ⟨hp,he ▸ C.plus _ hw,he⟩
  rw [hu] at he
  exact .inr ⟨hp,he ▸ C.minus _ hw⟩

lemma near_site (hz : z ∈ A.home) (h : 0 < A.light D e δ z) :
    A.site D e p (A.disk D e z) = z :=
  ((C.split_side h).resolve_right (fun h' => h'.2 hz)).2.2

lemma near_front (hz : z ∈ A.home) (h : 0 < A.light D e δ z) :
    0 < A.cosine D e p z := by
  have hh := C.facing _ (C.active h).2
  rwa [C.near_site hz h] at hh

lemma center_light : A.light D e δ (A.site D e p 0) = 1 := by
  rw [(A.light_eq D e δ (A.site_source D e p _)).self_of_nhds,comp_apply,
    A.disk_site D e p (by rw [norm_zero]; exact limit_pos D.positive)]
  exact stop_near C.pos (by simpa using C.pos.le)

lemma center_home : A.site D e p 0 ∈ A.home :=
  C.plus _ (by simp [C.pos.le])

lemma grow (hz : z ∈ A.home) (h : 0 < A.light D e δ z) (hw : A.disk D e z ≠ 0) :
    ∃ c : ℝ → A.B.Space, c 0 = z ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ c 0 ∧
      (∃ s < 0, HasDerivAt (A.cosine D e p ∘ c) s 0) ∧
      (∃ s ≤ 0, HasDerivAt (A.light D e δ ∘ c) s 0) ∧
      HasDerivAt (fun t => ‖A.disk D e (c t)‖^2) (2*‖A.disk D e z‖^2) 0 := by
  let u : ℝ → E 2 := fun t => (1+t) • A.disk D e z
  have hu : ContDiffAt ℝ ∞ u 0 := by unfold u; fun_prop
  have h0 : u 0 = A.disk D e z := by simp [u]
  have hs : ‖u 0‖ < limit D.d := by rw [h0]; exact A.foot_small D e C.small (C.active h).2
  let c := A.site D e p ∘ u
  have hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ c 0 :=
    (A.site_smooth D e p hs).comp 0 hu.contMDiffAt
  have he : A.disk D e ∘ c =ᶠ[𝓝 0] u :=
    (hu.continuousAt.norm.eventually (gt_mem_nhds hs)).mono fun _ hy => A.disk_site D e p hy
  refine ⟨c,by unfold c; rw [comp_apply,h0,C.near_site hz h],hc,
    C.decrease _ (C.active h).2 hw,?_,(grow_deriv _).congr_of_eventuallyEq ?_⟩
  · obtain ⟨s,ht,hd⟩ := stop_deriv C.pos (A.disk D e z)
    refine ⟨s,ht,hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [he] with t ht'
    rw [comp_apply,light,ite_eq_left (show A.foot D e (c t) ∈ D.chart.source from A.site_source D e p _)]
    exact congrArg (stop δ) ht'
  filter_upwards [he] with t ht
  exact congrArg (fun v : E 2 => ‖v‖^2) ht

end Caps
end Stage
end TwoLink.External.Morse
