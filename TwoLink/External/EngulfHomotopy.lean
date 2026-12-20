module

public import TwoLink.External.EngulfHomStep

/-!
# A relative regular homotopy for a plate in dimension five

In a simply connected five-manifold with vanishing second homology,
a plate of dimension one or two can be homotoped into any prescribed
cell containing its boundary. Throughout the homotopy, each time slice
is immersive, and only a compact subset of the interior moves.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Function Filter Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] {p : ℕ}

namespace Sweep

variable {H : E p × ℝ → X} {Ω : Set ((E p × ℝ) × X)}

theorem perturb_finite (hp : p ≤ 2) {ι : Type} (P : ι → Patch (E p × ℝ) X)
    (s : Finset (ι × Fin p)) (ho : IsOpen Ω) (hc : ∀ i, Ω ⊆ (P i).constraint)
    (h : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ H) (hm : Meets Ω H) :
    ∃ G : E p × ℝ → X, ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ G ∧ Meets Ω G ∧
      EqOn G H (⋃ i, (P i).K)ᶜ ∧
      ∀ z w, Lost G z w → Lost H z w ∧ ∀ j ∈ s, z ∈ (P j.1).core → w j.2 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨H,h,hm,fun _ _ => rfl,fun _ _ hw => ⟨hw,by simp⟩⟩
  | @insert j s _ ih =>
    obtain ⟨F,hF,hF',he,hr⟩ := ih
    obtain ⟨G,hG,hG',he',hr'⟩ :=
      (P j.1).perturb hp j.2 hF (fun x => hc _ (hF' x)) ho hF'
    refine ⟨G,hG,hG',?_,?_⟩
    · exact fun x hx => (he' (fun hh => hx (mem_iUnion.mpr ⟨j.1,hh⟩))).trans (he hx)
    intro z w hw
    obtain ⟨hf,hj⟩ := hr' z w hw
    obtain ⟨hh,hs⟩ := hr z w hf
    refine ⟨hh,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hj
    · exact hs k hk

variable [IsManifold (𝓡 5) ∞ X]

theorem regularize (hp : p ≤ 2) {V L : Set (E p × ℝ)}
    (hV : IsOpen V) (hL : IsCompact L) (hl : L ⊆ V)
    (h : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ H) (ho : IsOpen Ω) (hm : Meets Ω H)
    (hi : ∀ z ∉ L, ∀ w, Lost H z w → w = 0) :
    ∃ (G : E p × ℝ → X) (C : Set (E p × ℝ)), ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ G ∧
      Meets Ω G ∧ IsCompact C ∧ C ⊆ V ∧ EqOn G H Cᶜ ∧
      ∀ t x, Injective (mfderiv (𝓡 p) (𝓡 5) (fun x => G (x,t)) x) := by
  obtain ⟨ι,_,P,U,hu,hm',hu',hk,hc,hcover⟩ := Patch.cover hV hL hl h.continuous ho hm
  obtain ⟨G,hG,hG',he,hr⟩ := perturb_finite hp P Finset.univ hu hc h hm'
  refine ⟨G,⋃ i, (P i).K,hG,fun x => hu' (hG' x),
    isCompact_iUnion (fun i => (P i).compact),iUnion_subset hk,he,?_⟩
  intro t x
  apply (lost_iff_injective G (x,t)).mp
  intro w hw
  obtain ⟨hf,hs⟩ := hr (x,t) w hw
  by_cases hz : (x,t) ∈ L
  · obtain ⟨i,hj⟩ := mem_iUnion.mp (hcover hz)
    ext k
    exact hs (i,k) (Finset.mem_univ _) hj
  exact hi _ hz w hf

theorem regular_relative (hp : p ≤ 2) {f : E p → X} {D : Set (E p × ℝ)}
    (hs : ContMDiff (𝓡 p) (𝓡 5) ∞ f) (hi : ∀ x, Injective (mfderiv (𝓡 p) (𝓡 5) f x))
    (h : Continuous H) (ho : IsOpen Ω) (hm : Meets Ω H)
    (hD : IsCompact D) (hd : D ⊆ active p) (he : EqOn H (f ∘ Prod.fst) Dᶜ) :
    ∃ (G : E p × ℝ → X) (C : Set (E p × ℝ)), ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ G ∧
      Meets Ω G ∧ IsCompact C ∧ C ⊆ active p ∧ EqOn G (f ∘ Prod.fst) Cᶜ ∧
      ∀ t x, Injective (mfderiv (𝓡 p) (𝓡 5) (fun x => G (x,t)) x) := by
  have hs' : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ (f ∘ Prod.fst) :=
    hs.comp contDiff_fst.contMDiff
  have hh (z : E p × ℝ) (hz : z ∉ D) : ContMDiffAt 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ H z :=
    (hs' z).congr_of_eventuallyEq (eventuallyEq_of_mem (hD.isClosed.isOpen_compl.mem_nhds hz) he)
  obtain ⟨F,C,hF,hmF,hC,hc,heF⟩ := smooth_relative (active_open p) hD hd h ho hm hh
  have he' : EqOn F (f ∘ Prod.fst) (C ∪ D)ᶜ :=
    fun _ h => (heF (fun h' => h (Or.inl h'))).trans (he (fun h' => h (Or.inr h')))
  have hi' (z : E p × ℝ) (hz : z ∉ C ∪ D) (w : E p) (hw : Lost F z w) : w = 0 := by
    have hh' : F =ᶠ[𝓝 z] f ∘ Prod.fst :=
      eventuallyEq_of_mem ((hC.union hD).isClosed.isOpen_compl.mem_nhds hz) he'
    exact (lost_iff_injective (f ∘ Prod.fst) z).mpr (hi z.1) w ((lost_congr hh').mp hw)
  obtain ⟨G,B,hG,hmG,hB,hb,heG,hreg⟩ := regularize hp (active_open p)
    (hC.union hD) (union_subset hc hd) hF ho hmF hi'
  exact ⟨G,B ∪ (C ∪ D),hG,hmG,hB.union (hC.union hD),
    union_subset hb (union_subset hc hd),
    fun _ h => (heG (fun h' => h (Or.inl h'))).trans (he' (fun h' => h (Or.inr h'))),hreg⟩

end Sweep

open Sweep

variable [IsManifold (𝓡 5) ∞ X] [SimplyConnectedSpace X] [Subsingleton (Ambient.H₂ X)]

theorem engulf_homotopy (hp : p = 1 ∨ p = 2) (A : Cell X) (f : E p → X)
    (hs : ∀ x, ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x)
    (hi : ∀ x, Injective (mfderiv (𝓡 p) (𝓡 5) f x))
    (_hf : Injective f) (hb : f '' frontier (box p) ⊆ range A.map) :
    ∃ H : E p × ℝ → X, ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ H ∧
      (∀ x, H (x,0) = f x) ∧ (∀ x ∈ box p, H (x,1) ∈ range A.map) ∧
      (∃ L ⊆ interior (box p), IsCompact L ∧ ∀ x ∉ L, ∀ t, H (x,t) = f x) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ box p,
        Injective (mfderiv (𝓡 p) (𝓡 5) (fun x => H (x,t)) x) := by
  have hs' : ContMDiff (𝓡 p) (𝓡 5) ∞ f := hs
  obtain ⟨H,D,h,hD,hd,he,ht⟩ := continuous_move hp hs'.continuous hb
  let S := box p ×ˢ ({1} : Set ℝ)
  let Ω : Set ((E p × ℝ) × X) := Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' range A.map
  have ho : IsOpen Ω :=
    ((((box_compact p).isClosed.prod isClosed_singleton).isOpen_compl).preimage
      continuous_fst).union (A.open_range.preimage continuous_snd)
  have hm : Meets Ω H := by
    rintro ⟨x,t⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    have hz : (x,t) ∈ S := not_not.mp hn
    change H (x,t) ∈ range A.map
    rw [show t = 1 from hz.2]
    exact ht x hz.1
  obtain ⟨G,C,hG,hmG,hC,hc,heG,hreg⟩ :=
    regular_relative (by omega) hs' hi h ho hm hD hd he
  refine ⟨G,hG,fun x => heG (fun hx => lt_irrefl (0:ℝ) (hc hx).2),?_,
    ⟨Prod.fst '' C,image_subset_iff.mpr (fun _ hx => (hc hx).1),hC.image continuous_fst,
      fun x hx t => heG (fun h => hx ⟨(x,t),h,rfl⟩)⟩,fun t _ x _ => hreg t x⟩
  exact fun x hx => (hmG (x,1)).resolve_left (fun hn => hn ⟨hx,rfl⟩)

end TwoLink.External.Engulf
