module

public import TwoLink.External.RegularSeed
public import TwoLink.External.RegularInverse

/-!
# Normalize a transverse extension by a common inverse

The correction preserves the base coordinate and uses the actual
change in the defining function as its vertical coordinate. Its
differential on the compact zero section is the identity. This also
preserves any prescribed region where the coordinates were exact.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Topology
open Function Set Filter

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {P : RegularLevel A B D} {K J : Set A}

lemma identity_derivative {φ : A × B → A × B} {x : A} (h : DifferentiableAt ℝ φ (x,0))
    (h₁ : ∀ᶠ y in 𝓝 x, φ (y,0) = (y,0))
    (h₂ : HasFDerivAt (fun z => φ (x,z)) (ContinuousLinearMap.inr ℝ A B) 0) :
    fderiv ℝ φ (x,0) = ContinuousLinearMap.id ℝ _ := by
  let T := fderiv ℝ φ (x,0)
  have hd : HasFDerivAt φ T (x,0) := h.hasFDerivAt
  have hL := (hd.comp x (hasFDerivAt_prodMk_left x 0)).unique
    ((hasFDerivAt_prodMk_left x 0).congr_of_eventuallyEq h₁)
  have hR := (hd.comp 0 (hasFDerivAt_prodMk_right x 0)).unique h₂
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  have hu : T (u,0) = (u,0) := DFunLike.congr_fun hL u
  have hv : T (0,v) = (0,v) := DFunLike.congr_fun hR v
  change T (u,v) = (u,v)
  have he : (u,v) = (u,0) + (0,v) := by simp
  rw [he,map_add,hu,hv]

structure Lift (P : RegularLevel A B D) (K : Set A) where
  map : A × B → A
  center : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, map (y,0) = y
  smooth : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ map q
  change : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x,(0 : B)), P.g (map q) = q.2 + P.g q.1

namespace Seed

variable (T : P.Seed K)

def adjust (q : A × B) : A × B := (q.1,P.g (T.map q) - P.g q.1)

lemma adjust_center (y : A) : T.adjust (y,0) = (y,0) := by simp [adjust,T.center]

lemma adjust_smooth (hs : K ⊆ P.locus) {x : A} (hx : x ∈ K) :
    ∀ᶠ q in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ T.adjust q := by
  have ht : Tendsto T.map (𝓝 (x,(0 : B))) (𝓝 x) := by
    simpa only [T.center] using (T.smooth _ hx).self_of_nhds.continuousAt.tendsto
  have hu := P.opened.mem_nhds (hs hx).1
  have hv : Tendsto (Prod.fst : A × B → A) (𝓝 (x,0)) (𝓝 x) := continuous_fst.continuousAt
  filter_upwards [T.smooth _ hx,ht hu,hv hu] with z hz hm hn
  exact contDiffAt_fst.prodMk (((P.smooth.contDiffAt (P.opened.mem_nhds hm)).comp z hz).sub
    ((P.smooth.contDiffAt (P.opened.mem_nhds hn)).comp z contDiffAt_fst))

lemma adjust_derivative (hs : K ⊆ P.locus) {x : A} (hx : x ∈ K) :
    (fderiv ℝ T.adjust (x,0)).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ _,(identity_derivative
    ((T.adjust_smooth hs hx).self_of_nhds.differentiableAt (by simp))
    (Eventually.of_forall T.adjust_center) ?_).symm⟩
  have hd : DifferentiableAt ℝ (fun z => T.map (x,z)) 0 :=
    ((T.smooth _ hx).self_of_nhds.comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ P.g (T.map (x,0)) := by
    rw [T.center]
    exact (P.smooth_at (hs hx)).differentiableAt (by simp)
  have hh := hg.hasFDerivAt.comp (f := fun z => T.map (x,z)) 0 hd.hasFDerivAt
  rw [T.center] at hh
  have he : (fderiv ℝ P.g x).comp (fderiv ℝ (fun z => T.map (x,z)) 0) =
      ContinuousLinearMap.id ℝ B := ContinuousLinearMap.ext (T.normal x hx)
  rw [he] at hh
  exact (hasFDerivAt_const x 0).prodMk (hh.sub_const (P.g x))

end Seed

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem Seed.normalize (T : P.Seed K) (hk : IsCompact K) (hs : K ⊆ P.locus) :
    ∃ F : P.Lift K, ∀ x ∈ K, ∀ᶠ q in 𝓝 (x,(0 : B)),
      T.adjust q = q → F.map q = T.map q := by
  let S := K ×ˢ ({0} : Set B)
  have hi : InjOn T.adjust S := by
    rintro ⟨x,u⟩ ⟨_,hu⟩ ⟨y,v⟩ ⟨_,hv⟩ h
    change u = 0 at hu
    change v = 0 at hv
    subst u v
    rw [T.adjust_center,T.adjust_center] at h
    exact h
  have hd (p : A × B) (hp : p ∈ S) : (fderiv ℝ T.adjust p).IsInvertible := by
    obtain ⟨x,z⟩ := p
    obtain rfl : z = 0 := hp.2
    exact T.adjust_derivative hs hp.1
  have hc (p : A × B) (hp : p ∈ S) : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ T.adjust z := by
    obtain ⟨x,z⟩ := p
    obtain rfl : z = 0 := hp.2
    exact T.adjust_smooth hs hp.1
  obtain ⟨e,he,hu,_,hi'⟩ := inverse_near_compact (hk.prod isCompact_singleton) hi hc hd
  have hfix (x : A) : e (x,0) = (x,0) := by rw [he,T.adjust_center]
  have ht (x : A) (hx : x ∈ K) : (x,0) ∈ e.target := by
    have h := e.map_source (hu (show (x,0) ∈ S from ⟨hx,rfl⟩))
    rwa [hfix] at h
  let F := T.map ∘ e.symm
  have h₁ (x : A) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, F (y,0) = y := by
    have h : Tendsto (fun y : A => (y,(0 : B))) (𝓝 x) (𝓝 (x,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h (e.open_source.mem_nhds (hu (show (x,0) ∈ S from ⟨hx,rfl⟩)))] with y hy
    have ha := e.left_inv hy
    rw [hfix] at ha
    rw [show F (y,0) = T.map (e.symm (y,0)) from rfl,ha,T.center]
  have h₂ (x : A) (hx : x ∈ K) : ∀ᶠ z in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ F z := by
    have h := e.left_inv (hu (show (x,0) ∈ S from ⟨hx,rfl⟩))
    rw [hfix] at h
    have ha := (e.symm.continuousAt (ht x hx)).tendsto
    rw [h] at ha
    filter_upwards [ha.eventually (T.smooth x hx),e.open_target.mem_nhds (ht x hx)] with z hz hz'
    exact hz.comp z (hi'.contDiffAt (e.open_target.mem_nhds hz'))
  have h₃ (x : A) (hx : x ∈ K) :
      ∀ᶠ z in 𝓝 (x,(0 : B)), P.g (F z) = z.2 + P.g z.1 := by
    filter_upwards [e.open_target.mem_nhds (ht x hx)] with z hz
    have ha := e.right_inv hz
    rw [he] at ha
    have hb := congrArg Prod.fst ha
    change (e.symm z).1 = z.1 at hb
    have hd : P.g (F z) - P.g (e.symm z).1 = z.2 := congrArg Prod.snd ha
    rw [hb] at hd
    exact sub_eq_iff_eq_add.mp hd
  refine ⟨⟨F,h₁,h₂,h₃⟩,?_⟩
  intro x hx
  filter_upwards [e.open_source.mem_nhds (hu (show (x,0) ∈ S from ⟨hx,rfl⟩))] with z hz
  intro h
  have ha := e.left_inv hz
  rw [he,h] at ha
  exact congrArg T.map ha

variable [FiniteDimensional ℝ D]

theorem exact_lift (P : RegularLevel A B D) (hk : IsCompact K) (hs : K ⊆ P.locus)
    (hj : IsCompact J) (hjk : J ⊆ K) {C : A × B → A} (hc : J ⊆ P.prescribed C) :
    ∃ F : P.Lift K, ∀ x ∈ J, ∀ᶠ q in 𝓝 (x,(0 : B)), q.1 ∈ P.locus → F.map q = C q := by
  obtain ⟨T,ht⟩ := P.seed hk hs hj hc
  obtain ⟨F,hf⟩ := T.normalize hk hs
  refine ⟨F,fun x hx => ?_⟩
  filter_upwards [ht x hx,hf x (hjk hx),(hc hx).2.1] with q hq hf' hc'
  intro hy
  refine (hf' ?_).trans (hq hy)
  unfold Seed.adjust
  rw [hq hy,hc' hy,hy.2,sub_zero]

end TwoLink.External.RegularLevel
