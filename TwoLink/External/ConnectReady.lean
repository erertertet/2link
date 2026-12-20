module

public import TwoLink.External.ConnectStraight
public import TwoLink.External.ConnectPaste

/-!
# A marked map with a standard projection in the arc tube

The deformation is supported in a compact subset of the exterior.
Thus all old regular levels and their marking germs are unchanged.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc.Tube

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    {B : A.Arc} (T : B.Tube)

def strip := middle ×ˢ ball (0 : Cross) T.r
def support := Icc (-6/7:ℝ) (6/7) ×ˢ closedBall (0 : Cross) (2*T.r/3)

lemma support_inside : T.support ⊆ interior T.strip := by
  rintro ⟨t,u⟩ ⟨ht,hu⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply prod_mem_nhds
  · exact Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  exact isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hu).trans_lt (by linarith [T.pos])))

lemma support_compact : IsCompact T.support := isCompact_Icc.prod (isCompact_closedBall _ _)

lemma strip_source : T.strip ⊆ T.e.source := fun z hz =>
  T.strip_mem (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)

lemma support_source : T.support ⊆ T.e.source :=
  T.support_inside.trans (interior_subset.trans T.strip_source)

lemma support_off {w : E 5} (hw : w ∈ T.e '' T.support) :
    w ∈ (⋃ j, (M.P j).locus)ᶜ := by
  obtain ⟨z,hz,rfl⟩ := hw
  exact (T.control z (T.support_source hz)).2.2.1 (interior_subset (T.support_inside hz)).1

def split : C(T.strip,Strip T.r) :=
  ⟨fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩),
    (continuous_subtypeVal.fst.subtype_mk _).prodMk (continuous_subtypeVal.snd.subtype_mk _)⟩

structure Ready where
  f : C(E 5,Y M.a)
  fixed : ∀ w ∉ T.e '' T.support, f w = M.f w
  strip_off : ∀ z ∈ T.strip, f (T.e z) ∉ range (MeridianAttach.center M.a)
  standard : ∀ z ∈ T.e.source, ‖z.2‖ < T.r/3 → f (T.e z) = disk M.a i (A.model z)

theorem prepare : Nonempty T.Ready := by
  obtain ⟨S⟩ := T.straight
  let g : C(T.strip,Y M.a) := ⟨fun z => (S.f (T.split z)).val,
    (S.f.continuous.comp T.split.continuous).subtypeVal⟩
  have he (x : T.strip) (hx : x.val ∉ T.support) : g x = M.f (T.e x.val) := by
    have h : 6/7 ≤ |x.val.1| ∨ 2*T.r/3 ≤ ‖x.val.2‖ := by
      by_contra! hu
      exact hx ⟨⟨by linarith [neg_le_abs x.val.1],by linarith [le_abs_self x.val.1]⟩,
        mem_closedBall_zero_iff.mpr hu.2.le⟩
    exact congrArg Subtype.val (S.fixed (T.split x) h)
  obtain ⟨F,hF,hf⟩ := paste_chart T.e T.support_compact T.support_inside T.strip_source M.f g he
  refine ⟨⟨F,hf,fun z hz => ?_,fun z hz hn => ?_⟩⟩
  · rw [show F (T.e z) = g ⟨z,hz⟩ from hF ⟨z,hz⟩]
    exact (S.f _).property
  by_cases hm : z ∈ T.strip
  · exact (hF ⟨z,hm⟩).trans (congrArg Subtype.val (S.exact_model (T.split ⟨z,hm⟩) hn.le))
  have hh : T.e z ∉ T.e '' T.support := by
    rintro ⟨u,hu,he⟩
    obtain rfl : u = z := T.e.injOn (T.support_source hu) hz he
    exact hm (interior_subset (T.support_inside hu))
  rw [hf _ hh]
  apply T.value hz
  by_contra! ht
  have hu : z.2 ∈ ball 0 T.r := by rw [T.source] at hz;exact hz.2
  exact hm ⟨⟨by linarith [neg_le_abs z.1],by linarith [le_abs_self z.1]⟩,hu⟩

namespace Ready

variable {T} (R : T.Ready)

lemma fibre (j : Fin m) (w : E 5) : w ∈ (M.P j).locus ↔ R.f w = MeridianAttach.center M.a j := by
  by_cases hw : w ∈ T.e '' T.support
  · have ho : w ∉ (M.P j).locus := fun h => T.support_off hw (mem_iUnion.mpr ⟨j,h⟩)
    obtain ⟨z,hz,rfl⟩ := hw
    exact iff_of_false ho fun h =>
      R.strip_off _ (interior_subset (T.support_inside hz)) ⟨j,h.symm⟩
  rw [R.fixed _ hw,M.fibre]

lemma germ {j : Fin m} {w : E 5} (hw : w ∈ (M.P j).locus) : R.f =ᶠ[𝓝 w] M.f := by
  have hn : w ∉ T.e '' T.support := fun h => T.support_off h (mem_iUnion.mpr ⟨j,hw⟩)
  have hc := (T.support_compact.image_of_continuousOn
    (T.e.continuousOn.mono T.support_source)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz
  exact R.fixed z hz

lemma outer {w : E 5} (hw : 9/10 ≤ ‖w‖) : R.f w = M.f w := by
  apply R.fixed
  rintro ⟨z,hz,rfl⟩
  exact hw.not_gt (T.control _ (T.support_source hz)).1

end Ready
end TwoLink.External.Meridian.Trace.Ends.Arc.Tube
