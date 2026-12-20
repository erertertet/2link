module

public import TwoLink.External.ParamSeparate

/-!
# Realizing the angular deformation in a two-dimensional normal plane

The pair of normal coordinates separates the points and tangent
vectors that the pointed deformation might identify. The coefficient
vanishes at both ends of the interval, where the original coordinate
maps are already diffeomorphisms.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold SurgerySpace
open scoped ContDiff Topology Manifold

structure Isotopy (k : Param) where
  f : Sphere 2 × ℝ → Patch 2 1
  smooth : ContMDiff (M 2) (Model 2 1) ∞ f
  first : ∀ x, f (x,0) = (k x,0)
  last : ∀ x, f (x,1) = (x,0)
  inj : ∀ t ∈ times, Injective (fun x => f (x,t))
  reg : ∀ t ∈ times, ∀ x, Injective (mfderiv (𝓡 2) (Model 2 1) (fun y => f (y,t)) x)

variable {q : Sphere 2} {k : Param} {A : Deform q k id}

lemma rescale {u : Sphere 2 → E 2} {x : Sphere 2} {r : ℝ}
    (hu : ContMDiffAt (𝓡 2) (𝓡 2) ∞ u x) (hr : r ≠ 0)
    (hi : Injective (mfderiv (𝓡 2) (𝓡 2) u x)) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => r • u y) x) := by
  have h : IsDiffImmersionAt (𝓡 2) (𝓡 2) (fun y => r • u y) x := by
    have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y => r • u y) x :=
      (show ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun _ : Sphere 2 => r) x from
        contMDiffAt_const).smul hu
    have ht : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun z : E 2 => r⁻¹ • z) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    apply IsDiffImmersionAt.of_comp (hs.mdifferentiableAt (by simp))
      ((ht _).mdifferentiableAt (by simp))
    apply (IsDiffImmersionAt.of_injective_of_finiteDimensional hi).congr
    exact Eventually.of_forall (fun y => inv_smul_smul₀ hr _)
  exact h.mfderiv_injective

namespace Separation

variable (S : Separation A)

def weight (t : ℝ) := t * (1-t)

def graph (p : Sphere 2 × ℝ) : Patch 2 1 := (A.f p,weight p.2 • S.read p.1)

lemma weight_zero {t : ℝ} (h : weight t = 0) : t = 0 ∨ t = 1 := by
  exact (mul_eq_zero.mp h).imp_right (fun he => (sub_eq_zero.mp he).symm)

lemma graph_inj {t : ℝ} (ht : t ∈ times) : Injective (fun x => S.graph (x,t)) := by
  intro x y he
  have hs : A.f (x,t) = A.f (y,t) := congrArg Prod.fst he
  by_cases hw : weight t = 0
  · rcases weight_zero hw with rfl|rfl
    · rw [A.first _ _ le_rfl,A.first _ _ le_rfl] at hs
      exact k.injective hs
    rw [A.last _ _ le_rfl,A.last _ _ le_rfl] at hs
    exact hs
  have hr : weight t • S.read x = weight t • S.read y := congrArg Prod.snd he
  exact S.unique ht hs (smul_right_injective _ hw hr)

lemma graph_reg {t : ℝ} (ht : t ∈ times) (x : Sphere 2) :
    Injective (mfderiv (𝓡 2) (Model 2 1) (fun y => S.graph (y,t)) x) := by
  have h₁ : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y => A.f (y,t)) :=
    A.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h₂ : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y => weight t • S.read y) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun _ : Sphere 2 => weight t) from
      contMDiff_const).smul S.smooth
  have hi : Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => A.f (y,t)) x) ∨
      Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => weight t • S.read y) x) := by
    by_cases hw : weight t = 0
    · left
      rcases weight_zero hw with rfl|rfl
      · rw [show (fun y => A.f (y,0)) = ⇑k from funext fun y => A.first y _ le_rfl]
        exact ((k.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
      rw [show (fun y => A.f (y,1)) = id from funext fun y => A.last y _ le_rfl,mfderiv_id]
      exact injective_id
    exact (S.regular x ht).imp_right (rescale (S.smooth x) hw)
  unfold graph
  rw [mfderiv_prodMk ((h₁ x).mdifferentiableAt (by simp))
    ((h₂ x).mdifferentiableAt (by simp))]
  intro v w he
  rcases hi with h|h
  · exact h (congrArg Prod.fst he)
  exact h (congrArg Prod.snd he)

def isotopy : Isotopy k where
  f := S.graph
  smooth := by
    have hw : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ weight :=
      contMDiff_iff_contDiff.mpr (by unfold weight;fun_prop)
    exact A.smooth.prodMk ((hw.comp contMDiff_snd).smul (S.smooth.comp contMDiff_fst))
  first x := by simp [graph,weight,A.first _ _ le_rfl]
  last x := by simp [graph,weight,A.last _ _ le_rfl]
  inj _ := S.graph_inj
  reg _ := S.graph_reg

end Separation

theorem Anchored.isotopy (H : Anchored q k) : Nonempty (Isotopy k) := by
  obtain ⟨A⟩ := H.pointed
  obtain ⟨S⟩ := A.separate
  exact ⟨S.isotopy⟩

end TwoLink.External.Param
