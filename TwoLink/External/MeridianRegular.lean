module

public import TwoLink.External.MeridianSurgery
public import TwoLink.External.NormalSection

/-!
# Submersive meridian coordinates on the compact fibres

A single coordinate reader suffices on every meridian chart. Its
values outside that chart do not enter the construction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Function Ambient MeridianAttach Filter Metric Manifold
open scoped Topology Manifold ContDiff

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L}

namespace State

variable (S : M.State) {i : Fin m} {x : S.V.Y}

def read (i : Fin m) (x : S.V.Y) : E 2 := invFun (disk M.a i) (S.f x)

lemma read_eq {v : E 2} (hv : ‖v‖ < 1) (he : S.f x = disk M.a i v) : S.read i x = v := by
  have h₀ : disk M.a i (S.read i x) = S.f x := invFun_eq ⟨v,he.symm⟩
  exact (disk_unique M.a hv (he.symm.trans h₀.symm)).2.symm

lemma read_zero (hx : x ∈ S.fibre i) : S.read i x = 0 :=
  S.read_eq (by simp) hx

lemma near (hx : x ∈ S.fibre i) :
    ∀ᶠ y in 𝓝 x, S.f y = disk M.a i (S.read i y) ∧ ‖S.read i y‖ < 1 := by
  have he : S.f x ∈ range (MeridianAttach.inside M.a i) :=
    ⟨⟨0,mem_ball_self zero_lt_one⟩,Eq.symm hx⟩
  filter_upwards [S.f.continuous.continuousAt.eventually
    ((inside_open M.a i).isOpen_range.eventually_mem he)] with y hy
  obtain ⟨v,hv⟩ := hy
  have hv' := mem_ball_zero_iff.mp v.property
  rw [S.read_eq hv' hv.symm]
  exact ⟨hv.symm,hv'⟩

def Regular : Prop := ∀ i, ∀ z ∈ S.V.region ∩ S.fibre i, NormalShift.Regular (S.read i) z

lemma translations (h : S.Regular) (i : Fin m) :
    ∃ G : NormalShift.Motion S.V.Y,
      ∀ z ∈ S.V.region ∩ S.fibre i, NormalShift.Translates (S.read i) G.go z :=
  NormalShift.regular_uniform (S.compact i) (h i)

theorem normal_germ {G : NormalShift.Motion S.V.Y} (hx : x ∈ S.fibre i)
    (ht : NormalShift.Translates (S.read i) G.go x) :
    ∀ᶠ q in 𝓝 (x,(0:E 2)), q.1 ∈ S.fibre i → S.f (G.go q) = disk M.a i q.2 := by
  have hv : Tendsto G.go (𝓝 (x,0)) (𝓝 x) := by
    simpa only [G.center] using (G.smooth x).self_of_nhds.continuousAt.tendsto
  filter_upwards [hv.eventually (S.near hx),ht] with q hq hq' ha
  rw [hq.1,hq',S.read_zero ha,zero_add]

end State

namespace Hole

variable (D : M.Hole) {i : Fin m} {x : E 5}

lemma read_germ (hx : x ∈ (M.P i).locus) :
    D.state.read i =ᶠ[𝓝 x] (M.P i).g := by
  filter_upwards [(M.P i).opened.mem_nhds hx.1] with y hy
  exact D.state.read_eq (M.small i y hy) (M.value i y hy)

lemma section_at (hx : x ∈ (M.P i).locus) (hn : ‖x‖ ≤ 1) :
    ∃ s : E 2 → E 5, s 0 = x ∧ ContMDiffAt (𝓡 2) (𝓡 5) ∞ s 0 ∧
      ∀ᶠ v in 𝓝 (0:E 2), D.state.read i (s v) = v := by
  let p : (M.P i).Space := ⟨x,hx⟩
  have h₀ : p ∈ (D.T i).base :=
    (D.T i).covers p ⟨hx,mem_closedBall_zero_iff.mpr hn⟩
  have hu : (p,(0:E 2)) ∈ (D.T i).source := ⟨h₀,mem_ball_self (D.T i).pos⟩
  refine ⟨fun v => (D.T i).map (p,v),(D.T i).center p h₀,
    ((D.T i).regular _ hu).contMDiffAt.comp _
      (contMDiffAt_const.prodMk contMDiffAt_id),?_⟩
  filter_upwards [ball_mem_nhds (0:E 2) (D.T i).pos,ball_mem_nhds (0:E 2) zero_lt_one]
    with v hv hv'
  exact D.state.read_eq (mem_ball_zero_iff.mp hv') ((D.T i).value ⟨h₀,hv⟩)

theorem regular : D.state.Regular := by
  intro i x hx
  have h : x ∈ (M.P i).locus := by
    rw [← D.fibre]
    exact hx.2
  refine ⟨?_,D.section_at h (D.H.mem_region.mp hx.1).1⟩
  filter_upwards [eventually_eventually_nhds.mpr (D.read_germ h),
    (M.P i).opened.mem_nhds h.1] with z he hz
  exact ((M.P i).smooth.contDiffAt ((M.P i).opened.mem_nhds hz)).contMDiffAt.congr_of_eventuallyEq he

end Hole

theorem start_regular (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ (M : Trace L) (S : M.State), S.Regular := by
  obtain ⟨M⟩ := trace hm L
  obtain ⟨D⟩ := M.hole
  exact ⟨M,D.state,D.regular⟩

end TwoLink.External.Meridian.Trace
