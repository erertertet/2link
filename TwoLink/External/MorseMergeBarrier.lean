module

public import TwoLink.External.MorseRimHeight
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Regular

/-!
# The first height at which an isolated minimum can escape

Take the infimum of the strict sublevel heights at which a given
minimum can be joined to a lower marked set. Compactness of paths
shows that escape is impossible at the infimum itself. A compact
barrier around the minimum places this height strictly above it.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge

open scoped Topology unitInterval
open Set Function Filter

variable {X : Type} [TopologicalSpace X] {S W K D : Set X} {x : X}
    {f : X → ℝ} {a : ℝ}

lemma no_exit (hs : IsPreconnected S) (hx : x ∈ S) (hi : x ∈ interior W)
    (hf : ∀ z ∈ S, z ∉ frontier W) : S ⊆ interior W := by
  have h : S ⊆ interior W ∪ (closure W)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure W
    · exact Or.inl (by_contra fun hn => hf z hz ⟨h,hn⟩)
    exact Or.inr h
  exact hs.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hi ho => ho (subset_closure (interior_subset hi))) h ⟨x,hx,hi⟩

def escape (f : X → ℝ) (x : X) (D : Set X) :=
  {t : ℝ | ∃ z ∈ D, JoinedIn (f ⁻¹' Iio t) x z}

lemma lower (f : X → ℝ) (x : X) (D : Set X) : BddBelow (escape f x D) := by
  refine ⟨f x,?_⟩
  rintro _ ⟨_,_,h⟩
  exact le_of_lt h.mem.1

lemma escape_exists (hk : IsPathConnected K) (hx : x ∈ K) (hd : (K ∩ D).Nonempty)
    (ht : ∀ z ∈ K, f z ≤ 1) {t : ℝ} (h : 1 < t) : t ∈ escape f x D := by
  obtain ⟨y,hy,hy'⟩ := hd
  exact ⟨y,hy',(hk.joinedIn x hx y hy).mono (fun _ hz => (ht _ hz).trans_lt h)⟩

lemma level_le (hk : IsPathConnected K) (hx : x ∈ K) (hd : (K ∩ D).Nonempty)
    (ht : ∀ z ∈ K, f z ≤ 1) : sInf (escape f x D) ≤ 1 := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  exact hr'.not_ge (csInf_le (lower _ _ _) (escape_exists hk hx hd ht hr))

lemma not_escape (hf : Continuous f) (x : X) (D : Set X) :
    sInf (escape f x D) ∉ escape f x D := by
  rintro ⟨y,hy,p,hp⟩
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn (f := f ∘ p) univ_nonempty
    (hf.comp p.continuous).continuousOn
  have h : f (p s) < sInf (escape f x D) := hp s
  obtain ⟨r,hr,hr'⟩ := exists_between h
  exact hr'.not_ge (csInf_le (lower _ _ _) ⟨y,hy,p,fun t => (hs (mem_univ t)).trans_lt hr⟩)

variable [T2Space X]

lemma barrier (hf : Continuous f) (hk : IsCompact W) (hx : x ∈ interior W)
    (hd : ∀ y ∈ W, y ∉ D) (ht : ∀ y ∈ frontier W, a < f y)
    (hne : (escape f x D).Nonempty) : a < sInf (escape f x D) := by
  have hb : ∃ b > a, ∀ z ∈ frontier W, b ≤ f z := by
    by_cases h : (frontier W).Nonempty
    · have hc := hk.of_isClosed_subset isClosed_frontier
        (show frontier W ⊆ W by rw [hk.isClosed.frontier_eq];exact sdiff_subset)
      obtain ⟨z,hz,hg⟩ := hc.exists_isMinOn h hf.continuousOn
      exact ⟨f z,ht z hz,fun _ h => hg h⟩
    exact ⟨a+1,by linarith,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨b,hb,h⟩ := hb
  refine hb.trans_le (le_csInf hne ?_)
  rintro t ⟨z,hz,hj⟩
  by_contra! hlt
  let V := pathComponentIn (f ⁻¹' Iio t) x
  have hv : IsPathConnected V := isPathConnected_pathComponentIn hj.mem.1
  have ha (u : X) (hu : u ∈ V) (hf : u ∈ frontier W) : False :=
    (h _ hf).not_gt ((show f u < t from pathComponentIn_subset hu).trans hlt)
  exact hd z (interior_subset ((no_exit hv.isConnected.isPreconnected
    (mem_pathComponentIn_self hj.mem.1) hx ha) hj)) hz

variable [LocallyCompactSpace X]

theorem level_gt (hf : Continuous f) (hs : ∀ᶠ z in 𝓝 x, z ≠ x → f x < f z)
    (hd : ∀ z ∈ D, f z < f x) (hne : (escape f x D).Nonempty) :
    f x < sInf (escape f x D) := by
  let U := {z | z ≠ x → f x < f z}
  have hu : {x} ⊆ interior U := singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hs)
  obtain ⟨W,hw,hx,he⟩ := exists_compact_between isCompact_singleton isOpen_interior hu
  have h := hx (mem_singleton x)
  apply barrier hf hw h _ _ hne
  · intro z hz hd'
    have h₁ := hd z hd'
    exact h₁.not_ge (interior_subset (he hz) (ne_of_apply_ne _ h₁.ne)).le
  intro z hz
  rw [hw.isClosed.frontier_eq] at hz
  exact interior_subset (he hz.1) (fun e => hz.2 (e.symm ▸ h))

end TwoLink.External.Morse.Merge
