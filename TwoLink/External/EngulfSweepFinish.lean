module

public import TwoLink.External.EngulfSweepProfile
public import TwoLink.External.EngulfSweepCover
public import TwoLink.External.EngulfHomotopy
public import TwoLink.External.EngulfTilesFinish

/-!
# Engulfing compact surfaces in a 2-connected smooth 5-manifold

At each time, finitely many patches suffice to advance the entire plate
through a short time interval. Accumulation of counterexamples would
therefore persist through the homotopy. This is impossible at the last
time, when the given cell already contains the whole plate. After the
one-dimensional case, the same argument applies to two-dimensional
plates by first adding the finitely many exceptional straight intervals.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  [T2Space X] [IsManifold (𝓡 5) ∞ X]
  {p : ℕ} {K : Set X}

namespace Sweep

variable {F : E p × ℝ → X} {L : Set (E p)} {t : ℝ}

theorem local_advance (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F)
    (hi : ∀ x ∈ box p, Injective (mfderiv (𝓡 p) (𝓡 5) (slice F t) x))
    (hl : L ⊆ interior (box p)) (hc : IsCompact L)
    (he : ∀ x ∉ L, ∀ s r, F (x,s) = F (x,r)) :
    ∀ᶠ z in 𝓝 (t,t), Acc K (slice F z.1) → Acc K (slice F z.2) := by
  classical
  choose P y b hP hr hb hb' using
    fun x : L => movePatch_at hp (slice_smooth hs t) hi (hl x.property)
  let U (x : L) := interior {z | (b x).h z = 1}
  have hu : L ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hb' ⟨x,hx⟩)⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) hu
  have aux (D : Finset L) : ∃ a : E p → ℝ, ContDiff ℝ ∞ a ∧
      (∀ x ∈ ⋃ i ∈ D, U i, a x = 1) ∧
      ∀ᶠ z in 𝓝 (t,t), Acc K (slice F z.1) → Acc K (timed F a z) := by
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0,contDiff_const,by simp,Eventually.of_forall fun z h => ?_⟩
      rw [show timed F (fun _ => 0) z = slice F z.1 by funext x; simp [timed,slice]]
      exact h
    | @insert i D _ ih =>
      obtain ⟨a,ha,heq,h⟩ := ih
      let c x := a x + (1-a x)*(b i).h x
      have hsm : ContDiff ℝ ∞ c := ha.add ((contDiff_const.sub ha).mul (b i).smooth)
      have hd (x) (hx : a x ≠ c x) : (P i).H.h x = 1 :=
        hb i x (fun he' => hx (by simp [c,he']))
      refine ⟨c,hsm,?_,?_⟩
      · rw [Finset.set_biUnion_insert]
        rintro x (hx|hx)
        · have hh : (b i).h x = 1 := interior_subset hx
          simp [c,hh]
        · simp [c,heq x hx]
      filter_upwards [h,(P i).advance h₀ h₁ hp hk hs (hP i) (hr i) ha hsm hd]
        with z h' hh
      exact hh ∘ h'
  obtain ⟨a,_,ha,h⟩ := aux S
  filter_upwards [h] with z hz h'
  have heq : timed F a z = slice F z.2 := by
    funext x
    by_cases hx : x ∈ L
    · simp only [timed,ha _ (hS hx),mul_one,add_sub_cancel,slice]
    · exact he x hx _ _
  rw [← heq]
  exact hz h'

lemma propagate {R : ℝ → Prop}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 (t,t), R z.1 → R z.2) (h₀ : R 0) :
    R 1 := by
  let S := {t | R t}
  have yes (t) (ht : t ∈ Icc (0:ℝ) 1) (hr : R t) : t ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (h t ht).curry_nhds.self_of_nhds.mono fun _ he => he hr
  have hc : Icc (0:ℝ) 1 ⊆ interior S ∪ interior Sᶜ := by
    intro t ht
    by_cases hr : R t
    · exact Or.inl (yes t ht hr)
    · right
      apply mem_interior_iff_mem_nhds.mpr
      exact (h t ht).curry_nhds.mono fun _ h' => mt h'.self_of_nhds hr
  have hs := isPreconnected_Icc.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) hc
    ⟨0,⟨le_rfl,zero_le_one⟩,yes _ ⟨le_rfl,zero_le_one⟩ h₀⟩
  exact interior_subset (hs ⟨zero_le_one,le_rfl⟩)

end Sweep

open Sweep

variable [SimplyConnectedSpace X] [Subsingleton (Ambient.H₂ X)]

theorem add_plate (hp : p = 1 ∨ p = 2) (h₁ : p = 2 → AddPlate 1 X) :
    AddPlate p X := by
  intro K hk A ha f hs hi hf hb hd
  by_contra h
  have hbad : Bad K f := ⟨hf.injOn,hd,h⟩
  obtain ⟨F,hF,h₀,hend,⟨L,hl,hc,he⟩,hr⟩ := engulf_homotopy hp A f hs hi hf hb
  have hacc : Acc K (slice F 0) := by
    rw [show slice F 0 = f from funext h₀]
    exact hbad.acc hs
  have hh := propagate (R := fun t => Acc K (slice F t))
    (fun t ht => local_advance add_point h₁ hp hk hF (hr t ht) hl hc
      (fun x hx s r => (he x hx s).trans (he x hx r).symm)) hacc
  exact hh.not_covered A ha hend

theorem add_edge : AddPlate 1 X := add_plate (Or.inl rfl) (by simp)

theorem add_square : AddPlate 2 X := add_plate (Or.inr rfl) (fun _ => add_edge)

theorem engulfs : Engulfs X := engulfs_of_plates add_point add_edge add_square

theorem engulf (hk : Thin K) : ∃ A : Cell X, K ⊆ range A.map := engulfs K hk

end TwoLink.External.Engulf
