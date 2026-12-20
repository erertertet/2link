module

public import TwoLink.External.ConnectBlock

/-!
# Regularity of the new marking at the disk centers

Inside the closed support block, the inverse arc chart identifies
the marking with the smooth regular model. Outside the block, a
germ of the old marking suffices at each original zero.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach Connect Connect.Neck

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}

def RegularAt (M : Trace L) (f : C(E 5,Y M.a)) (j : Fin m) (w : E 5) : Prop :=
  ∃ g : E 5 → E 2, g w = 0 ∧ Surjective (fderiv ℝ g w) ∧
    ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z ∧ f z = disk M.a j (g z)

structure Modification (M : Trace L) where
  f : C(E 5,Y M.a)
  outer : ∀ w : E 5, 9/10 ≤ ‖w‖ → f w = M.f w
  regular : ∀ j w, f w = center M.a j → M.RegularAt f j w

lemma old_regular {f : C(E 5,Y M.a)} {w : E 5}
    (hf : f =ᶠ[𝓝 w] M.f) (hw : w ∈ (M.P i).locus) : M.RegularAt f i w := by
  refine ⟨(M.P i).g,hw.2,(M.P i).regular _ hw.1 hw.2,?_⟩
  filter_upwards [hf,(M.P i).opened.mem_nhds hw.1] with z hz hu
  exact ⟨(M.P i).smooth.contDiffAt ((M.P i).opened.mem_nhds hu),hz.trans (M.value _ _ hu)⟩

namespace Ends.Arc.Tube

variable {A : M.Ends i} {B : A.Arc} {T : B.Tube} {z : Box}

lemma inverse_surjective (T : B.Tube) (hz : z ∈ T.e.source) :
    Surjective (fderiv ℝ T.e.symm (T.e z)) := by
  have hl := (T.smooth.contDiffAt (T.e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hr := (T.inverse.contDiffAt
    (T.e.open_target.mem_nhds (T.e.map_source hz))).differentiableAt (by simp)
  have he : T.e.symm ∘ T.e =ᶠ[𝓝 z] id := by
    filter_upwards [T.e.open_source.mem_nhds hz] with u hu
    exact T.e.left_inv hu
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hr hl,fderiv_id] at hh
  exact fun v => ⟨fderiv ℝ T.e z v,DFunLike.congr_fun hh v⟩

namespace Change

variable (D : T.Change)

lemma regular_inside (hz : z ∈ T.zone) (h : D.f (T.e z) = MeridianAttach.center M.a i) :
    M.RegularAt D.f i (T.e z) := by
  let G := replacement A.J T.radius
  have hs := T.zone_source hz
  have ht := T.e.map_source hs
  have hg : G z = 0 := by unfold G replacement;rw [(D.zero_iff hz).mp h,map_zero]
  have hr : Surjective (fderiv ℝ G z) := replacement_regular A.J T.radius_pos hg
  have hd : ContDiff ℝ ∞ G := replacement_smooth _ _
  have he := T.inverse.contDiffAt (T.e.open_target.mem_nhds ht)
  refine ⟨G ∘ T.e.symm,by rw [comp_apply,T.e.left_inv hs,hg],?_,?_⟩
  · rw [fderiv_comp (T.e z) (hd.differentiable (by simp) _) (he.differentiableAt (by simp)),
      T.e.left_inv hs]
    exact hr.comp (T.inverse_surjective hs)
  have hu : ∀ᶠ w in 𝓝 (T.e z), T.e.symm w ∈ T.zone :=
    he.continuousAt.eventually (T.zone_open.eventually_mem (by rw [T.e.left_inv hs];exact hz))
  filter_upwards [T.e.open_target.mem_nhds ht,hu] with w hw hw'
  exact ⟨hd.contDiffAt.comp _ (T.inverse.contDiffAt (T.e.open_target.mem_nhds hw)),
    (congrArg D.f (T.e.right_inv hw)).symm.trans (D.model _ hw')⟩

theorem regular (j : Fin m) (w : E 5) (hw : D.f w = MeridianAttach.center M.a j) :
    M.RegularAt D.f j w := by
  by_cases h : w ∈ T.block
  · obtain ⟨z,hz,rfl⟩ := h
    have hj : j = i := (disk_unique M.a (i := j) (z := 0) (by simp)
      (hw.symm.trans (D.model _ (T.patch_zone hz)))).1
    subst j
    exact D.regular_inside (T.patch_zone hz) hw
  have hh := (D.ready.fibre j w).mpr ((D.fixed _ h).symm.trans hw)
  have he : D.f =ᶠ[𝓝 w] D.ready.f := by
    filter_upwards [T.block_compact.isClosed.isOpen_compl.mem_nhds h] with z hz
    exact D.fixed _ hz
  exact old_regular (he.trans (D.ready.germ hh)) hh

def modification : M.Modification := ⟨D.f,fun _ h => D.outer h,D.regular⟩

end Change
end Ends.Arc.Tube
end TwoLink.External.Meridian.Trace
