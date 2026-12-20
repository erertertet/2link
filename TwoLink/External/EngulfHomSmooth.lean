module

public import TwoLink.External.EngulfHomPatch

/-!
# Relative smoothing into an arbitrary smooth five-manifold

The source is a finite-dimensional Euclidean space. On a compact set
of nonsmooth points, use finitely many target cells. A patch replacement
preserves smoothness at all previously smooth points.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Metric Function Filter
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : D → X} {Ω : Set (D × X)}

namespace Patch

variable (P : Patch D X)

lemma coord_smooth (hc : Meets P.constraint H) {x : D} (hx : x ∈ P.K)
    (h : ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ H x) :
    ContDiffAt ℝ ∞ (P.coord H) x :=
  contMDiffAt_iff_contDiffAt.mp
    ((P.cell.inv_diff (show H x ∈ range P.cell.map from hc x hx)).1.comp x h)

lemma core_sub : P.core ⊆ P.K := by
  intro x hx
  by_contra hn
  exact zero_ne_one ((P.vanishes x hn).symm.trans (interior_subset hx))

variable [FiniteDimensional ℝ D]

theorem repair (h : Continuous H) (hc : Meets P.constraint H)
    (ho : IsOpen Ω) (hm : Meets Ω H) :
    ∃ G : D → X, Continuous G ∧ Meets Ω G ∧ EqOn G H P.Kᶜ ∧
      ∀ x, x ∈ P.core ∨ ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ H x →
        ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ G x := by
  obtain ⟨δ,hδ,ht⟩ := P.tolerance h hc ho hm
  obtain ⟨g,hg,hd⟩ := RelativeSmooth.compact_approx P.compact (P.coord_cont h hc) hδ
  let w (x : D) := P.b x • (g x - P.coord H x)
  have hw (x : D) (hx : x ∉ P.K) : w x = 0 := by simp [w,P.vanishes x hx]
  let G := P.shift H w
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,
    ht w hw (fun x hx => RelativeSmooth.cutoff_bound (P.bounds x) (hd x hx)),
    fun x hx => P.shift_out (hw x hx),?_⟩
  · intro x
    by_cases hx : x ∈ P.K
    · have hu := P.coord_cont h hc x hx
      have hv : ContinuousAt w x := P.smooth.continuous.continuousAt.smul
        (hg.continuous.continuousAt.sub hu)
      exact (P.cell.continuous.continuousAt.comp (hu.add hv)).congr_of_eventuallyEq
        (P.shift_germ h hc hx w)
    exact h.continuousAt.congr_of_eventuallyEq (P.off_germ hx hw)
  · rintro x (hx|hs)
    · apply ((P.cell.regular _).contMDiffAt.comp x hg.contDiffAt.contMDiffAt).congr_of_eventuallyEq
      filter_upwards [P.shift_germ h hc (P.core_sub hx) w,
        mem_interior_iff_mem_nhds.mp hx] with y hy hy'
      change P.b y = 1 at hy'
      change P.shift H w y = _
      rw [hy,comp_apply,Pi.add_apply,show w y = P.b y • (g y - P.coord H y) from rfl,
        hy',one_smul,add_sub_cancel,comp_apply]
    by_cases hx : x ∈ P.K
    · have hu := P.coord_smooth hc hx hs
      have hv : ContDiffAt ℝ ∞ w x := P.smooth.contDiffAt.smul (hg.contDiffAt.sub hu)
      exact ((P.cell.regular _).contMDiffAt.comp x (hu.add hv).contMDiffAt).congr_of_eventuallyEq
        (P.shift_germ h hc hx w)
    exact hs.congr_of_eventuallyEq (P.off_germ hx hw)

end Patch

variable [FiniteDimensional ℝ D]

lemma repair_finite {ι : Type} (P : ι → Patch D X) (s : Finset ι)
    (ho : IsOpen Ω) (hc : ∀ i, Ω ⊆ (P i).constraint) (h : Continuous H) (hm : Meets Ω H) :
    ∃ G : D → X, Continuous G ∧ Meets Ω G ∧ EqOn G H (⋃ i ∈ s, (P i).K)ᶜ ∧
      ∀ x, x ∈ (⋃ i ∈ s, (P i).core) ∨ ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ H x →
        ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ G x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨H,h,hm,fun _ _ => rfl,fun x hx => hx.resolve_left (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨F,hF,hF',he,hr⟩ := ih
    obtain ⟨G,hG,hG',he',hr'⟩ := (P i).repair hF (fun x => hc i (hF' x)) ho hF'
    refine ⟨G,hG,hG',?_,?_⟩
    · rw [Finset.set_biUnion_insert,compl_union]
      exact fun x hx => (he' hx.1).trans (he hx.2)
    · intro x hx
      rw [Finset.set_biUnion_insert] at hx
      exact hr' x ((or_assoc.mp hx).imp_right (hr x))

variable [IsManifold (𝓡 5) ∞ X]

theorem smooth_relative {V L : Set D} (hV : IsOpen V) (hL : IsCompact L) (hl : L ⊆ V)
    (h : Continuous H) (ho : IsOpen Ω) (hm : Meets Ω H)
    (hs : ∀ x ∉ L, ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ H x) :
    ∃ (G : D → X) (C : Set D), ContMDiff 𝓘(ℝ,D) (𝓡 5) ∞ G ∧ Meets Ω G ∧
      IsCompact C ∧ C ⊆ V ∧ EqOn G H Cᶜ := by
  obtain ⟨ι,_,P,U,hu,hm',hu',hk,hc,hcover⟩ := Patch.cover hV hL hl h ho hm
  obtain ⟨G,_,hg,he,hr⟩ := repair_finite P Finset.univ hu hc h hm'
  simp only [Finset.mem_univ,iUnion_true] at he hr
  refine ⟨G,⋃ i, (P i).K,?_,fun x => hu' (hg x),
    isCompact_iUnion (fun i => (P i).compact),iUnion_subset hk,he⟩
  intro x
  exact hr x (or_iff_not_imp_left.mpr fun hx => hs x (mt (@hcover x) hx))

end TwoLink.External.Engulf.Sweep
