module

public import TwoLink.External.ConnectFrames

/-!
# Axial and transverse derivatives of an arc chart
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff
open Set Function Metric Filter

abbrev Box := ℝ × Cross

def column (F : Box → E 5) (t : ℝ) : Frame :=
  (fderiv ℝ F (t,0)).comp (ContinuousLinearMap.inr ℝ _ _)

def linear (g : ℝ → E 5) (Q : ℝ → Frame) (z : Box) := g z.1 + Q z.1 z.2

variable {F : Box → E 5} {g : ℝ → E 5} {Q : ℝ → Frame} {t : ℝ}

lemma column_spec (hf : DifferentiableAt ℝ F (t,0)) :
    HasFDerivAt (fun z => F (t,z)) (column F t) 0 :=
  hf.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right t 0)

lemma axis_deriv (hf : DifferentiableAt ℝ F (t,0))
    (he : ∀ᶠ s in 𝓝 t, F (s,0) = g s) (z : Box) :
    fderiv ℝ F (t,0) z = z.1 • deriv g t + column F t z.2 := by
  have h := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t 0)).congr_of_eventuallyEq
    (f₁ := g) (by exact he.mono fun _ h => h.symm)
  have h₁ := DFunLike.congr_fun h.fderiv z.1
  rw [fderiv_eq_smul_deriv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] at h₁
  rw [h₁]
  change _ = _ + fderiv ℝ F (t,0) (0,z.2)
  rw [← map_add,show (z.1,(0:Cross)) + (0,z.2) = z by simp]

lemma axis_injective_iff (hf : DifferentiableAt ℝ F (t,0))
    (he : ∀ᶠ s in 𝓝 t, F (s,0) = g s) :
    Injective (fderiv ℝ F (t,0)) ↔ Transverse (deriv g t) (column F t) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi s z hz
    have hh : (s,z) = (0 : Box) := hi (s,z) ((axis_deriv hf he _).trans hz)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  intro h z hz
  obtain ⟨h₁,h₂⟩ := h z.1 z.2 ((axis_deriv hf he _).symm.trans hz)
  exact Prod.ext h₁ h₂

lemma linear_center (g : ℝ → E 5) (Q : ℝ → Frame) (t : ℝ) :
    linear g Q (t,0) = g t := by simp [linear]

lemma linear_smooth (hg : ContDiffAt ℝ ∞ g t) (hq : ContDiffAt ℝ ∞ Q t) :
    ContDiffAt ℝ ∞ (linear g Q) (t,0) :=
  (hg.comp (t,(0:Cross)) contDiffAt_fst).add
    ((hq.comp (t,(0:Cross)) contDiffAt_fst).clm_apply contDiffAt_snd)

lemma linear_column (hg : ContDiffAt ℝ ∞ g t) (hq : ContDiffAt ℝ ∞ Q t) :
    column (linear g Q) t = Q t := by
  have h := column_spec ((linear_smooth hg hq).differentiableAt (by simp))
  exact h.unique ((Q t).hasFDerivAt.const_add (g t))

lemma linear_injective (hg : ContDiffAt ℝ ∞ g t) (hq : ContDiffAt ℝ ∞ Q t)
    (ht : Transverse (deriv g t) (Q t)) :
    Injective (fderiv ℝ (linear g Q) (t,0)) := by
  rw [axis_injective_iff ((linear_smooth hg hq).differentiableAt (by simp))
    (Eventually.of_forall (linear_center g Q)),linear_column hg hq]
  exact ht

lemma column_twist (σ : E 3 ≃L[ℝ] E 3) (hf : DifferentiableAt ℝ F (t,0)) (z : Cross) :
    column (fun p => F (p.1,twist σ p.2)) t z = column F t (twist σ z) := by
  have hs : DifferentiableAt ℝ (fun p : Box => F (p.1,twist σ p.2)) (t,0) := by
    apply DifferentiableAt.comp (g := F) (f := fun p : Box => (p.1,twist σ p.2))
    · simp; exact hf
    fun_prop
  have h : HasFDerivAt (fun y => F (t,twist σ y))
      ((column F t).comp (twist σ).toContinuousLinearMap) 0 :=
    (show HasFDerivAt (fun y => F (t,y)) (column F t) (twist σ 0) by
      rw [map_zero];exact column_spec hf).comp _ (twist σ).hasFDerivAt
  exact DFunLike.congr_fun ((column_spec hs).unique h) z

end TwoLink.External.Meridian.Connect
