module

public import TwoLink.External.ParamShell
public import TwoLink.External.ParamInner
public import TwoLink.External.FibreParam

/-!
# Smooth sliceness for the prescribed parametrizations

Splice the graph annuli to the shrunken slice disks. This recovers
the exact maps of the original ordered link, with a uniform radial
collar, without requiring a classification of sphere diffeomorphisms.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube
open scoped ContDiff Topology Manifold

variable {m : ℕ} {L : TwoLink m} {k : Fin m → Param}

namespace Shell

variable (S : Shell L k) (D : SliceDisks (changeParam L k)) (i : Fin m)

def glued (x : E 3) := if ‖x‖ < 1/2 then Inner.f D i x else S.f i x

lemma core {x : E 3} (hx : ‖x‖ < 1/2) :
    S.glued D i =ᶠ[𝓝 x] Inner.f D i := by
  filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hx)] with y hy
  exact ite_eq_left hy

lemma outer {x : E 3} (hx : 1/2 ≤ ‖x‖) :
    S.glued D i =ᶠ[𝓝 x] S.f i := by
  rcases hx.eq_or_lt with he|ht
  · have hm : Tendsto (fun z : E 3 => ‖z‖) (𝓝 x) (𝓝 (1/2:ℝ)) := by
      rw [he]
      exact continuous_norm.continuousAt
    filter_upwards [hm.eventually (Inner.rim D i),
      hm (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy hp
    change 0 < ‖y‖ at hp
    unfold glued
    split_ifs with hs
    · have hi := hy hs.le (angle y)
      have ho := S.start i (angle y) hp (by linarith : ‖y‖ ≤ 5/8)
      have he' : ‖y‖ • (angle y).val = y := Uncap.out_polar (norm_pos_iff.mp hp)
      rw [he'] at hi ho
      exact hi.trans ho.symm
    rfl
  filter_upwards [continuous_norm.continuousAt (lt_mem_nhds ht)] with y hy
  exact ite_eq_right (not_lt.mpr (le_of_lt hy))

lemma regular_glued (x : E 3) :
    ContDiffAt ℝ ∞ (S.glued D i) x ∧ Injective (fderiv ℝ (S.glued D i) x) := by
  rcases lt_or_ge ‖x‖ (1/2) with h|h
  · obtain ⟨hs,hi⟩ := Inner.regular D i h.le
    exact ⟨hs.congr_of_eventuallyEq (S.core D i h),
      by rw [(S.core D i h).fderiv_eq];exact hi⟩
  obtain ⟨hs,hi⟩ := S.regular i (norm_pos_iff.mp (by linarith : 0 < ‖x‖))
  exact ⟨hs.congr_of_eventuallyEq (S.outer D i h),
    by rw [(S.outer D i h).fderiv_eq];exact hi⟩

lemma tiny (x : E 3) : ‖S.glued D i x‖ < 1/2 ↔ ‖x‖ < 1/2 := by
  by_cases hx : ‖x‖ < 1/2
  · exact iff_of_true (by rw [(S.core D i hx).self_of_nhds];exact Inner.small D i hx) hx
  rw [(S.outer D i (not_lt.mp hx)).self_of_nhds,S.norm]

lemma unique {i j : Fin m} {x y : E 3} (he : S.glued D i x = S.glued D j y) :
    i = j ∧ x = y := by
  have hh : ‖x‖ < 1/2 ↔ ‖y‖ < 1/2 := by rw [← S.tiny D i,he,S.tiny]
  by_cases hx : ‖x‖ < 1/2
  · have hy := hh.mp hx
    rw [(S.core D i hx).self_of_nhds,(S.core D j hy).self_of_nhds] at he
    exact Inner.unique D hx.le hy.le he
  have hy := not_lt.mp (mt hh.mpr hx)
  have hx' := not_lt.mp hx
  rw [(S.outer D i hx').self_of_nhds,(S.outer D j hy).self_of_nhds] at he
  exact S.dimensions (norm_pos_iff.mp (by linarith : 0 < ‖x‖))
    (norm_pos_iff.mp (by linarith : 0 < ‖y‖)) he

def disks : SliceDisks L where
  disk := S.glued D
  smooth i x _ := (S.regular_glued D i x).1
  immersion i x _ := (S.regular_glued D i x).2
  inj _ _ _ _ _ he := (S.unique D he).2
  inside i := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    by_cases h : ‖x‖ < 1/2
    · exact ((S.tiny D i _).mpr h).trans (by norm_num)
    rw [(S.outer D i (not_lt.mp h)).self_of_nhds,S.norm]
    exact mem_ball_zero_iff.mp hx
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hij (S.unique D he.symm).1
  collar := by
    refine ⟨3/4,by norm_num,by norm_num,?_⟩
    intro i x r hr
    have hp : 0 < r := by linarith [hr.1]
    have hn : 1/2 ≤ ‖r • x.val‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_eq_of_mem_sphere,mul_one]
      linarith [hr.1]
    exact (S.outer D i hn).self_of_nhds.trans (S.finish i x hr.1)

end Shell

theorem prescribed (hm : 2 ≤ m) (h : SmoothlySlice (changeParam L k)) :
    SmoothlySlice L := by
  obtain ⟨D⟩ := h
  obtain ⟨T,ht⟩ := smoothProductTube hm L
  let q := angle (0:E 3)
  let A (i : Fin m) := linear (k i) q
  let u (i : Fin m) := (projective (A i)).trans (k i)
  let S : Shell L u := ⟨T,ht,fun i => (anchor (k i) q).isotopy.some⟩
  exact ⟨S.disks (project A D)⟩

end TwoLink.External.Param

namespace TwoLink.External.Meridian.Trace.Family

variable {m : ℕ} {L : TwoLink m} {M : Trace L} (F : Family M)

theorem slice (hc : F.AllConnected)
    (h : ∀ (G : Family M) (j : Fin m), PathConnectedSpace (G.B j).K → G.Resolves j)
    (hm : 2 ≤ m) : SmoothlySlice L := by
  obtain ⟨_,h'⟩ := F.slice_changed hc h hm
  exact Param.prescribed hm h'

end TwoLink.External.Meridian.Trace.Family
