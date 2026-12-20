module

public import TwoLink.External.ParamAnchor

/-!
# A family of level maps near a fixed point

Recording the time makes local injectivity uniform in the parameter.
The proof also gives the differential criterion for gluing an angular
isotopy into a radial collar.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold
open scoped ContDiff Topology Manifold

abbrev M (n : ℕ) := (𝓡 n).prod 𝓘(ℝ,ℝ)

variable {n : ℕ}

def levels (f : Sphere 2 × ℝ → Sphere n) (p : Sphere 2 × ℝ) := (f p,p.2)

lemma level_deriv {f : Sphere 2 × ℝ → Sphere n} {x : Sphere 2} {t : ℝ}
    (hf : ContMDiffAt (M 2) (𝓡 n) ∞ f (x,t)) :
    Injective (mfderiv (M 2) (M n) (levels f) (x,t)) ↔
    Injective (mfderiv (𝓡 2) (𝓡 n) (fun y => f (y,t)) x) := by
  have hd := hf.mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt (𝓡 2) (M 2) (fun y => (id y,t)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have eq (u) := mfderiv_comp_apply x (f := fun y => (id y,t)) hd h₁ u
  simp only [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,
    mfderiv_const] at eq
  unfold levels
  rw [injective_iff_map_eq_zero,injective_iff_map_eq_zero,
    mfderiv_prodMk hd mdifferentiableAt_snd,mfderiv_snd]
  constructor
  · intro h u hu
    have h' := h (u,0) (Prod.ext ((eq u).symm.trans hu) rfl)
    exact congrArg Prod.fst h'
  rintro h ⟨u,v⟩ hv
  have hv' : v = 0 := congrArg Prod.snd hv
  subst v
  exact Prod.ext (h u ((eq u).trans (congrArg Prod.fst hv))) rfl

lemma local_level {p : Sphere 2 × ℝ} {f : Sphere 2 × ℝ → Sphere 2 × ℝ}
    (h : IsImmersionAt (M 2) (M 2) ∞ f p) : ∃ U ∈ 𝓝 p, InjOn f U := by
  refine ⟨h.domChart.source,h.domChart.open_source.mem_nhds h.mem_domChart_source,?_⟩
  have he (z) (hz : z ∈ h.domChart.source) :
      h.codChart (f z) = h.equiv (h.domChart z,0) := by
    have hz' : z ∈ (h.domChart.extend (M 2)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := h.writtenInCharts ((h.domChart.extend (M 2)).map_source hz')
    rw [comp_apply,comp_apply,(h.domChart.extend (M 2)).left_inv hz'] at hh
    exact hh
  intro y hy z hz h'
  have hh := h.equiv.injective ((he y hy).symm.trans ((congrArg h.codChart h').trans (he z hz)))
  exact h.domChart.injOn hy hz (congrArg Prod.fst hh)

abbrev times := Icc (0:ℝ) 1

theorem uniform {q : Sphere 2} {f : Sphere 2 × ℝ → Sphere 2}
    (hf : ∀ t ∈ times, ∀ᶠ p in 𝓝 (q,t), ContMDiffAt (M 2) (𝓡 2) ∞ f p)
    (hd : ∀ t ∈ times, Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => f (y,t)) q)) :
    ∃ U ∈ 𝓝 q, ∀ t ∈ times, InjOn (fun x => f (x,t)) U ∧
      ∀ x ∈ U, Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => f (y,t)) x) := by
  let D := {q} ×ˢ times
  have hi : InjOn (levels f) D := by
    rintro ⟨x,t⟩ ⟨hx,_⟩ ⟨y,s⟩ ⟨hy,_⟩ he
    have ht := congrArg Prod.snd he
    exact Prod.ext ((show x = q from hx).trans (show y = q from hy).symm) ht
  have hm : ∀ p ∈ D, IsImmersionAt (M 2) (M 2) ∞ (levels f) p := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : x = q := hx
    refine NormalForm.immersion ?_ ?_ ((hf t ht).mono fun _ hp => hp.prodMk contMDiffAt_snd)
      (IsDiffImmersionAt.of_injective_of_finiteDimensional
        ((level_deriv (hf t ht).self_of_nhds).mpr (hd t ht))) ?_
    · simp [ModelWithCorners.IsInteriorPoint,M]
    · simp [ModelWithCorners.IsInteriorPoint,M]
    intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩
  obtain ⟨V,hv,ho,hj⟩ := RegularLevel.uniform_inj (isCompact_singleton.prod isCompact_Icc) hi
    (fun p hp => (hm p hp).continuousAt) (fun p hp => local_level (hm p hp))
  let W := {p | IsImmersionAt (M 2) (M 2) ∞ (levels f) p}
  have hw : IsOpen W := IsOpen.isImmersionAt
  have hs : D ⊆ V ∩ W := fun p hp => ⟨hv hp,hm p hp⟩
  obtain ⟨U,T,hu,_,hq,ht,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.inter hw) hs
  refine ⟨U,hu.mem_nhds (hq (mem_singleton q)),fun t ht' => ⟨?_,?_⟩⟩
  · intro x hx y hy he
    exact congrArg Prod.fst (hj (h (show (x,t) ∈ U ×ˢ T from ⟨hx,ht ht'⟩)).1
      (h (show (y,t) ∈ U ×ˢ T from ⟨hy,ht ht'⟩)).1 (Prod.ext he rfl))
  intro x hx
  have h' : IsImmersionAt (M 2) (M 2) ∞ (levels f) (x,t) :=
    (h (show (x,t) ∈ U ×ˢ T from ⟨hx,ht ht'⟩)).2
  have hs' : ContMDiffAt (M 2) (𝓡 2) ∞ f (x,t) :=
    contMDiffAt_fst.comp (x,t) h'.contMDiffAt
  exact (level_deriv hs').mp (h'.mfderiv_injective (by simp))

end TwoLink.External.Param
