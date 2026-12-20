module

public import TwoLink.External.ConnectModel

/-!
# Regularity of the replacement

The axial derivative works off the waist. At the waist a radial
line in the level factor replaces the axial direction. The second
normal derivative is the same at every zero.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect.Neck

open scoped Topology ContDiff
open Function Set Filter Trace.Ends

variable {R : ℝ} {z : Box}

lemma pair {f g : ℝ → ℝ} {s a b : ℝ} (hf : HasDerivAt f a s) (hg : HasDerivAt g b s) :
    HasDerivAt (fun t => (f t,g t)) (a,b) s := by
  have h := (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  simpa using h

lemma hit {c : ℝ → Box} {s a b : ℝ} (hc : DifferentiableAt ℝ c s) (he : c s = z)
    (hz : cut R z = 0) (h₁ : HasDerivAt (fun t => basic R (c t)) a s)
    (h₂ : HasDerivAt (fun t => (c t).2.2) b s) :
    ∃ v, fderiv ℝ (cut R) z v = (a,b) := by
  subst z
  obtain ⟨h,hw⟩ := cut_zero_iff.mp hz
  have hd := (((cut_smooth R).differentiable (by simp)) (c s)).hasFDerivAt
  have hh := hd.comp_hasDerivAt s hc.hasDerivAt
  have hq : HasDerivAt (cut R ∘ c) (a,b) s := by
    apply (pair h₁ h₂).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (scalar_germ R (le_one_of_zero h) hw)] with t ht
    exact Prod.ext ht rfl
  exact ⟨_,hh.unique hq⟩

lemma vertical (hz : cut R z = 0) : ∃ v, fderiv ℝ (cut R) z v = (0,1) := by
  obtain ⟨t,u,w⟩ := z
  obtain rfl : w = 0 := (cut_zero_iff.mp hz).2
  exact hit (c := fun s => (t,u,s)) (s := 0) (by fun_prop) rfl hz
    (hasDerivAt_const 0 (profile t - rise R u)) (hasDerivAt_id' 0)

lemma horizontal (hR : 0 < R) (hz : cut R z = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ v, fderiv ℝ (cut R) z v = (a,0) := by
  obtain ⟨t,u,w⟩ := z
  by_cases ht : t = 0
  · subst t
    have he : 1 - rise R u = 0 := by
      have hh := (cut_zero_iff.mp hz).1
      simpa [basic,profile] using hh
    have hs := (slope hR (sub_eq_zero.mp he).symm).const_sub (profile 0)
    exact ⟨-(-2/3),by norm_num,hit (c := fun s => (0,s • u,w)) (s := 1)
      (by fun_prop) (by simp) hz hs (hasDerivAt_const _ _)⟩
  exact ⟨-2*t,mul_ne_zero (by norm_num) ht,hit (c := fun s => (s,u,w)) (s := t)
    (by fun_prop) rfl hz ((profile_deriv t).sub_const (rise R u)) (hasDerivAt_const _ _)⟩

theorem cut_regular (hR : 0 < R) (hz : cut R z = 0) :
    Surjective (fderiv ℝ (cut R) z) := by
  obtain ⟨v,hv⟩ := vertical hz
  obtain ⟨a,ha,u,hu⟩ := horizontal hR hz
  rintro ⟨x,y⟩
  refine ⟨(x/a) • u + y • v,?_⟩
  rw [map_add,map_smul,map_smul,hv,hu]
  simp [Prod.smul_mk,smul_eq_mul,div_mul_cancel₀ _ ha]

theorem replacement_regular (J : Trace.PlaneFrame) (hR : 0 < R)
    (hz : replacement J R z = 0) :
    Surjective (fderiv ℝ (replacement J R) z) := by
  have he : cut R z = 0 := J.injective (hz.trans (map_zero _).symm)
  have hh := J.hasFDerivAt.comp z ((cut_smooth R).differentiable (by simp) z).hasFDerivAt
  change Surjective (fderiv ℝ (J ∘ cut R) z)
  rw [hh.fderiv]
  exact J.surjective.comp (cut_regular hR he)

end TwoLink.External.Meridian.Connect.Neck
