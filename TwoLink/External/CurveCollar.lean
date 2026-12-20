module

public import TwoLink.External.CurveRibbon
public import TwoLink.External.CurveWindow

/-!
# Uniform collar control for the ribbon

The two charts of the new annulus will consist of the open part of
the ribbon and a wide strip inside U. Near the axis and the core their
overlap has two pieces, each with an explicit coordinate transition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {U : Tube X} {W : Window} {b : Sphere 1} {L w : ℝ} {R : ℝ × ℝ → X} {γ : ℝ → X}

structure Collar (U : Tube X) (b : Sphere 1) (W : Window) (L w : ℝ) (R : ℝ × ℝ → X) :
    Prop where
  pos : 0 < w
  short : 2*w < L
  chart : ∀ t ∈ Icc 0 L, ∀ v, |v| ≤ w → IsLocalDiffeomorphAt plane (𝓡 2) ∞ R (t,v)
  inj : InjOn R (Icc 0 L ×ˢ Icc (-w) w)
  meet : ∀ t ∈ Icc 0 L, ∀ v, |v| ≤ w → ∀ x s, |s| ≤ w →
    (R (t,v) = U.map (x,s) ↔
      t = s ∧ x = rotate (v+W.d) b ∨ t = L+s ∧ x = rotate v b)

variable [T2Space X]

theorem Ribbon.collar (h : U.Ribbon (rotate W.d b) b γ L w R) (hL : 0 < L)
    (ha : MapsTo γ (Ioo 0 L) U.traceᶜ) : ∃ r, U.Collar b W L r R := by
  let P := fun z : (ℝ × Sphere 1) × ℝ × ℝ =>
    R (z.1.1,z.2.1) = U.map (z.1.2,z.2.2) ↔
      z.1.1 = z.2.2 ∧ z.1.2 = rotate (z.2.1+W.d) b ∨
      z.1.1 = L+z.2.2 ∧ z.1.2 = rotate z.2.1 b
  let K := Icc 0 L ×ˢ (univ : Set (Sphere 1))
  have hs : ∀ y ∈ K, ∀ᶠ z in 𝓝 (y,((0:ℝ),(0:ℝ))), P z := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    have hc : ContinuousAt (fun z : (ℝ × Sphere 1) × ℝ × ℝ => (z.1.1,z.2.1))
        ((t,x),((0:ℝ),(0:ℝ))) := by fun_prop
    rcases ht.1.eq_or_lt with rfl|ht'
    · have hn : ∀ᶠ z : (ℝ × Sphere 1) × ℝ × ℝ in 𝓝 (((0:ℝ),x),((0:ℝ),(0:ℝ))),
          z.1.1 < L+z.2.2 :=
        (continuous_fst.fst.continuousAt.eventually_lt
          (continuous_const.add continuous_snd.snd).continuousAt (by simpa using hL))
      filter_upwards [hc.eventually h.left,hn] with z hz hz'
      unfold P
      rw [hz,standard,sub_zero,← rotate_add,U.emb.injective.eq_iff,Prod.mk.injEq]
      exact ⟨fun h => Or.inl ⟨h.2,h.1.symm⟩,fun h => by
        rcases h with h|h
        · exact ⟨h.2.symm,h.1⟩
        exact False.elim (hz'.ne h.1)⟩
    rcases ht.2.eq_or_lt with rfl|ht''
    · have hn : ∀ᶠ z : (ℝ × Sphere 1) × ℝ × ℝ in 𝓝 ((t,x),((0:ℝ),(0:ℝ))),
          z.2.2 < z.1.1 :=
        continuous_snd.snd.continuousAt.eventually_lt continuous_fst.fst.continuousAt hL
      filter_upwards [hc.eventually h.right,hn] with z hz hz'
      unfold P
      rw [hz,standard,U.emb.injective.eq_iff,Prod.mk.injEq,sub_eq_iff_eq_add',and_comm]
      exact ⟨fun h => Or.inr ⟨h.1,h.2.symm⟩,fun h => by
        rcases h with h|h
        · exact False.elim (hz'.ne h.1.symm)
        exact ⟨h.1,h.2.symm⟩⟩
    have h₁ := (h.chart t ht 0 (by simpa using h.pos.le)).contMDiffAt.continuousAt.comp (f := fun z : (ℝ × Sphere 1) × ℝ × ℝ => (z.1.1,z.2.1)) hc
    have h₂ : ContinuousAt (fun z : (ℝ × Sphere 1) × ℝ × ℝ => U.map (z.1.2,z.2.2))
        ((t,x),((0:ℝ),(0:ℝ))) :=
      U.emb.continuous.continuousAt.comp (by fun_prop)
    have hn := (h₁.ne_iff_eventually_ne h₂).mp (by
      change R (t,0) ≠ U.map (x,0)
      rw [h.along t ht]
      exact fun he => ha ⟨ht',ht''⟩ ⟨x,he.symm⟩)
    have hn₁ : ∀ᶠ z : (ℝ × Sphere 1) × ℝ × ℝ in 𝓝 ((t,x),((0:ℝ),(0:ℝ))),
        z.2.2 < z.1.1 :=
      continuous_snd.snd.continuousAt.eventually_lt continuous_fst.fst.continuousAt ht'
    have hn₂ : ∀ᶠ z : (ℝ × Sphere 1) × ℝ × ℝ in 𝓝 ((t,x),((0:ℝ),(0:ℝ))),
        z.1.1 < L+z.2.2 :=
      continuous_fst.fst.continuousAt.eventually_lt (continuous_const.add
        continuous_snd.snd).continuousAt (by simpa using ht'')
    filter_upwards [hn,hn₁,hn₂] with z hz h₁ h₂
    exact iff_of_false hz (fun h => h.elim (fun k => h₁.ne k.1.symm) (fun k => h₂.ne k.1))
  obtain ⟨d,hd,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (uniform_fibre (isCompact_Icc.prod isCompact_univ) hs)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min h.pos (lt_min hd (show 0 < L/2 by positivity)))
  obtain ⟨hw,hd',hrL⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).mp hr'
  refine ⟨r,hr,by linarith,fun t ht v hv => h.chart t ht v (hv.trans hw.le),
    h.inj.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg hw.le) hw.le)),?_⟩
  intro t ht v hv x s hs
  have hh : (v,s) ∈ Metric.closedBall ((0:ℝ),(0:ℝ)) d := by
    simpa [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq] using
      And.intro (hv.trans hd'.le) (hs.trans hd'.le)
  exact hs' hh (t,x) ⟨ht,mem_univ _⟩

end TwoLink.External.Curve.Tube
