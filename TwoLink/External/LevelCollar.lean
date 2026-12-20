module

public import TwoLink.External.MorseFlowCollarModel
public import TwoLink.External.MorseLevel
public import TwoLink.External.MorseRimInverse
public import TwoLink.External.RegularInverse
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Two-sided collars of a compact regular level

An end shift gives a diffeomorphism near each zero-time point.
Injectivity and the height formula hold on one common open strip.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open Function Set Filter Topology Manifold Metric NormalForm
open scoped ContDiff Topology Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X]
  {f : X → ℝ} {c : ℝ} (L : Level 2 f c)

include L in
theorem Level.end_shift [T2Space X] [SecondCountableTopology X]
    (hc : IsCompact (f ⁻¹' {c})) : Nonempty (EndShift 3 f c) := by
  obtain ⟨F,hF,_⟩ := (Shift.still 3 X).complete L.smooth hc L.regular
  exact ⟨⟨F.exactSet f,F.open_exact _,fun _ h => hF h,⟨F.go,fun x _ => F.center x,
    fun x _ => F.smooth x,fun _ hx => hx⟩⟩⟩

namespace EndShift

variable (P : EndShift 3 f c)

def collar (q : L.Space × ℝ) := P.lift.go (L.incl q.1,q.2)

omit [IsManifold (𝓡 3) ∞ X] in
lemma collar_zero (x : L.Space) : P.collar L (x,0) = L.incl x :=
  P.lift.center _ (P.covers _ (L.height x))

lemma near (x : L.Space) : ∀ᶠ p in 𝓝 (x,(0:ℝ)),
    ContMDiffAt (timeModel 2) (𝓡 3) ∞ (P.collar L) p ∧ f (P.collar L p) = c + p.2 := by
  have h : ContMDiff (timeModel 2) (timeModel 3) ∞
      (fun p : L.Space × ℝ => (L.incl p.1,p.2)) :=
    (L.incl_smooth.comp contMDiff_fst).prodMk contMDiff_snd
  have hx := P.covers _ (L.height x)
  filter_upwards [(h (x,0)).continuousAt.eventually (P.lift.smooth _ hx),
    (h (x,0)).continuousAt.eventually (P.lift.change _ hx)] with z hz he
  exact ⟨hz.comp z (h z),he.trans (congrArg (· + z.2) (L.height _))⟩

lemma collar_deriv (x : L.Space) :
    Injective (mfderiv (timeModel 2) (𝓡 3) (P.collar L) (x,0)) := by
  let g (z : X) := f z - c
  have hg : Smooth 3 g := L.smooth.sub contMDiff_const
  have hf := (P.near L x).self_of_nhds.1.mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt (𝓡 2) (timeModel 2) (fun z => (id z,(0:ℝ))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hr : g ∘ P.collar L =ᶠ[𝓝 (x,(0:ℝ))] Prod.snd := by
    filter_upwards [P.near L x] with z hz
    rw [comp_apply,show g (P.collar L z) = f (P.collar L z) - c from rfl,hz.2,add_sub_cancel_left]
  have h₂ := hr.mfderiv_eq (I := timeModel 2) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ ((hg _).mdifferentiableAt (by simp)) hf,mfderiv_snd] at h₂
  rw [injective_iff_map_eq_zero]
  rintro ⟨u,v⟩ h
  have hv := DFunLike.congr_fun h₂ (u,v)
  let T := tangentSpaceCast 𝓘(ℝ,ℝ) (0:ℝ) (g (P.collar L (x,0)))
  change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g (P.collar L (x,0))
    (mfderiv (timeModel 2) (𝓡 3) (P.collar L) (x,0) (u,v)) = T v at hv
  rw [h,map_zero] at hv
  have hev : v = 0 := T.injective (hv.symm.trans (map_zero T).symm)
  subst v
  have hu := mfderiv_comp_apply x (f := fun z => (id z,(0:ℝ))) hf h₁ u
  rw [show P.collar L ∘ (fun z => (id z,(0:ℝ))) = L.incl from funext (P.collar_zero L),
    mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
    mfderiv_id,mfderiv_const] at hu
  exact Prod.ext (L.incl_derivative x ((hu.trans h).trans (map_zero _).symm)) rfl

lemma collar_local (x : L.Space) :
    IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ (P.collar L) (x,0) := by
  refine NormalForm.local_inverse ?_ ?_ ((P.near L x).mono fun _ h => h.1)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional (P.collar_deriv L x)) ?_
  · simp [ModelWithCorners.IsInteriorPoint,timeModel]
  · simp [ModelWithCorners.IsInteriorPoint]
  simp [Module.finrank_prod]

theorem strip [T2Space X] [CompactSpace L.Space] :
    ∃ r : ℝ, 0 < r ∧ InjOn (P.collar L) (univ ×ˢ ball 0 r) ∧
      ∀ p : L.Space × ℝ, |p.2| < r →
        IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ (P.collar L) p ∧
        f (P.collar L p) = c + p.2 := by
  let D := (univ : Set L.Space) ×ˢ ({0} : Set ℝ)
  have hi : InjOn (P.collar L) D := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
    obtain rfl : t = 0 := ht
    obtain rfl : s = 0 := hs
    rw [P.collar_zero,P.collar_zero] at he
    exact Prod.ext (L.injective he) rfl
  have hl : ∀ p ∈ D, IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ (P.collar L) p := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    exact P.collar_local L x
  obtain ⟨V,hv,ho,hj⟩ := RegularLevel.uniform_inj (isCompact_univ.prod isCompact_singleton) hi
    (fun p hp => (hl p hp).contMDiffAt.continuousAt) (by
      intro p hp
      obtain ⟨φ,hp',he⟩ := hl p hp
      refine ⟨φ.source,φ.open_source.mem_nhds hp',fun _ hx _ hy h => ?_⟩
      exact φ.toPartialEquiv.injOn hx hy ((he hx).symm.trans (h.trans (he hy))))
  let W := {p : L.Space × ℝ | IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ (P.collar L) p ∧
    f (P.collar L p) = c+p.2}
  have hw : D ⊆ V ∩ interior W := by
    refine subset_inter hv ?_
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    exact (eventually_local (P.collar_local L x)).and ((P.near L x).mono fun _ h => h.2)
  obtain ⟨U,T,_,hot,hu,ht,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.inter isOpen_interior) hw
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hot.mem_nhds (ht (mem_singleton _)))
  have H : univ ×ˢ ball 0 r ⊆ V ∩ interior W := fun _ hp => h ⟨hu hp.1,hs hp.2⟩
  exact ⟨r,hr,hj.mono (H.trans inter_subset_left),fun p hp =>
    interior_subset (s := W) (H ⟨mem_univ _,mem_ball_zero_iff.mpr hp⟩).2⟩

end EndShift
end TwoLink.External.Morse
