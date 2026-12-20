module

public import TwoLink.External.ParamMix

/-!
# Straightening the boundary map near one point

A pointed deformation is allowed to lose injectivity away from the
pole. It keeps the pole as a single regular preimage throughout.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold FrameTube Real
open scoped ContDiff Topology Manifold

abbrev Self := Sphere 2 → Sphere 2

structure Deform (q : Sphere 2) (a b : Self) where
  f : Sphere 2 × ℝ → Sphere 2
  smooth : ContMDiff (M 2) (𝓡 2) ∞ f
  first : ∀ x t, t ≤ 0 → f (x,t) = a x
  last : ∀ x t, 1 ≤ t → f (x,t) = b x
  pole : ∀ x t, f (x,t) = q ↔ x = q
  reg : ∀ t, Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => f (y,t)) q)

variable {q : Sphere 2} {k : Param} {a b c : Self}

lemma transition : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ smoothTransition :=
  contMDiff_iff_contDiff.mpr smoothTransition.contDiff

lemma regular_id {f : Self} (h : f =ᶠ[𝓝 q] id) :
    Injective (mfderiv (𝓡 2) (𝓡 2) f q) := by
  rw [h.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2),mfderiv_id]
  exact (tangentSpaceCast _ _ _).injective

theorem Anchored.straight (A : Anchored q k) :
    ∃ g : Self, Nonempty (Deform q k g) ∧ g =ᶠ[𝓝 q] id := by
  obtain ⟨U,hu,ht⟩ := A.turn_control
  obtain ⟨b,hb,ho,hz,hr⟩ := bump hu
  let w (p : Sphere 2 × ℝ) := b p.1 * smoothTransition p.2
  have ws : ContMDiff (M 2) 𝓘(ℝ,ℝ) ∞ w :=
    (hb.comp contMDiff_fst).smul (transition.comp contMDiff_snd)
  have wr (p : Sphere 2 × ℝ) : w p ∈ times :=
    ⟨mul_nonneg (hr p.1).1 (smoothTransition.nonneg _),
      (mul_le_of_le_one_right (hr p.1).1 (smoothTransition.le_one _)).trans (hr p.1).2⟩
  have wo (x) (hx : x ∉ U) (t) : w (x,t) = 0 := by simp [w,hz x hx]
  let f (p : Sphere 2 × ℝ) := A.turn (p.1,w p)
  have blend_zero (x : Sphere 2) : A.blend 0 x.val = A.g x.val := by
    simp [blend]
  have smooth : ContMDiff (M 2) (𝓡 2) ∞ f := by
    rintro ⟨x,t⟩
    have hn : A.blend (w (x,t)) x.val ≠ 0 := by
      by_cases hx : x ∈ U
      · exact (ht x hx _ (wr _)).1
      rw [wo x hx,blend_zero]
      exact A.nz _ (sphere_nonzero x)
    exact (A.turn_smooth (p := (x,w (x,t))) hn).comp (f := fun p => (p.1,w p)) (x,t)
      (contMDiffAt_fst.prodMk (ws (x,t)))
  let g (x : Sphere 2) := A.turn (x,b x)
  refine ⟨g,⟨⟨f,smooth,?_,?_,?_,?_⟩⟩,?_⟩
  · intro x t h
    have he : w (x,t) = 0 := by simp [w,smoothTransition.zero_of_nonpos h]
    rw [show f (x,t) = A.turn (x,w (x,t)) from rfl,he,turn,blend_zero,A.sphere]
  · intro x t h
    have he : w (x,t) = b x := by simp [w,smoothTransition.one_of_one_le h]
    rw [show f (x,t) = A.turn (x,w (x,t)) from rfl,he]
  · intro x t
    constructor
    · intro he
      by_cases hx : x ∈ U
      · exact (ht x hx _ (wr (x,t))).2 he
      change A.turn (x,w (x,t)) = q at he
      rw [wo x hx,turn,blend_zero,A.sphere] at he
      have hq : k q = q := by rw [← A.sphere,A.fix,angle_sphere]
      exact k.injective (he.trans hq.symm)
    rintro rfl
    exact A.turn_fix _
  · intro t
    have he : (fun x => f (x,t)) =ᶠ[𝓝 q] (fun x => A.turn (x,smoothTransition t)) := by
      filter_upwards [ho] with y hy
      simp [f,w,hy]
    rw [he.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2)]
    exact (tangentSpaceCast _ _ _).injective.comp (A.turn_regular _)
  filter_upwards [ho] with y hy
  simp [g,turn,blend,hy]

end TwoLink.External.Param
