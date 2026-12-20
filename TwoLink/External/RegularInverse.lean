module

public import TwoLink.External.SardChart

/-!
# A common inverse near a compact set

A locally injective map which is one-to-one on a compact set is
one-to-one on some neighborhood of that set. For a smooth map with
invertible derivative, the local inverses consequently agree on a
neighborhood of the image.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Topology
open Function Set Filter

lemma uniform_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y} (hk : IsCompact K) (hi : InjOn f K)
    (hc : ∀ x ∈ K, ContinuousAt f x) (hl : ∀ x ∈ K, ∃ V ∈ 𝓝 x, InjOn f V) :
    ∃ W, K ⊆ W ∧ IsOpen W ∧ InjOn f W := by
  let P := {z : X × X | f z.1 = f z.2 → z.1 = z.2}
  have hP : K ×ˢ K ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : f x = f y
    · obtain rfl : x = y := hi hx hy h
      obtain ⟨U,ho,hu⟩ := hl x hx
      exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset (prod_mem_nhds ho ho)
        (fun _ hz => hu hz.1 hz.2)
    have h₁ : ContinuousAt (f ∘ Prod.fst) (x,y) :=
      (hc x hx).comp (f := Prod.fst) continuousAt_fst
    have h₂ : ContinuousAt (f ∘ Prod.snd) (x,y) :=
      (hc y hy).comp (f := Prod.snd) continuousAt_snd
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((h₁.prodMk_nhds h₂)
        (isClosed_diagonal.isOpen_compl.mem_nhds h)) fun _ hz he => (hz he).elim)
  obtain ⟨U,W,hu,hw,hU,hW,hs⟩ := generalized_tube_lemma hk hk isOpen_interior hP
  exact ⟨U ∩ W,subset_inter hU hW,hu.inter hw,fun x hx y hy =>
    interior_subset (hs (show (x,y) ∈ U ×ˢ W from ⟨hx.1,hy.2⟩))⟩

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {K U : Set A} {f : A → B}

lemma inverse_on (ho : IsOpen U) (hi : InjOn f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    IsOpen (f '' U) ∧ ContDiffOn ℝ ∞ (invFunOn f U) (f '' U) := by
  have h (y : B) (hy : y ∈ f '' U) : f '' U ∈ 𝓝 y ∧ ContDiffAt ℝ ∞ (invFunOn f U) y := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨e,he,hx',hs,hc⟩ := Sard.inverse_chart ho hf hx (hd _ hx)
    have ht : f x ∈ e.target := he ▸ e.map_source hx'
    have hm (z : B) (hz : z ∈ e.target) : e.symm z ∈ U ∧ f (e.symm z) = z :=
      ⟨hs (e.map_target hz),by rw [← he,e.right_inv hz]⟩
    refine ⟨mem_of_superset (e.open_target.mem_nhds ht) (fun z hz => ⟨_,hm z hz⟩),?_⟩
    refine (hc.contDiffAt (e.open_target.mem_nhds ht)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    obtain ⟨h1,h2⟩ := invFunOn_pos (show ∃ x ∈ U, f x = z from ⟨_,hm z hz⟩)
    exact hi h1 (hm z hz).1 (h2.trans (hm z hz).2.symm)
  exact ⟨isOpen_iff_mem_nhds.mpr (fun y hy => (h y hy).1),
    fun y hy => (h y hy).2.contDiffWithinAt⟩

theorem inverse_near_compact (hk : IsCompact K) (hi : InjOn f K)
    (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hd : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph A B, (e : A → B) = f ∧ K ⊆ e.source ∧
      ContDiffOn ℝ ∞ f e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let V := interior {x | ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible}
  have hs : K ⊆ V := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr ((hf x hx).and
      (((hf x hx).self_of_nhds.continuousAt_fderiv (by simp)).eventually
        (hd x hx).eventually_nhds))
  have hv : ContDiffOn ℝ ∞ f V :=
    fun _ hx => (interior_subset hx).1.contDiffWithinAt
  have hl (x : A) (hx : x ∈ K) : ∃ W ∈ 𝓝 x, InjOn f W := by
    obtain ⟨e,he,hx',_⟩ := Sard.inverse_chart isOpen_interior hv (hs hx) (hd _ hx)
    exact ⟨_,e.open_source.mem_nhds hx',he ▸ e.injOn⟩
  obtain ⟨W,hw,ho,hinj⟩ := uniform_inj hk hi
    (fun _ hx => (hf _ hx).self_of_nhds.continuousAt) hl
  let U := V ∩ W
  have hu : IsOpen U := isOpen_interior.inter ho
  have hj : InjOn f U := hinj.mono inter_subset_right
  have hf' : ContDiffOn ℝ ∞ f U := hv.mono inter_subset_left
  obtain ⟨ht,hs'⟩ := inverse_on hu hj hf' (fun _ hy => (interior_subset hy.1).2)
  let e : OpenPartialHomeomorph A B := {
    toPartialEquiv := hj.toPartialEquiv f U
    continuousOn_toFun := hf'.continuousOn
    continuousOn_invFun := hs'.continuousOn
    open_source := hu
    open_target := ht }
  exact ⟨e,rfl,subset_inter hs hw,hf',hs'⟩

end TwoLink.External.RegularLevel
