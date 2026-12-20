module

public import TwoLink.External.CurveDehn

/-!
# Smooth rotation in full turns
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Real

@[simp] lemma rotate_int (n : ℤ) (x : Sphere 1) : rotate n x = x := by
  rw [rotate,mul_comm (2*π),Circle.exp_int_mul_two_pi,one_mul,Spin.vector_phase]

lemma rotate_one_periodic (x : Sphere 1) : Periodic (fun r => rotate r x) 1 :=
  fun r => (rotate_add r 1 x).trans (congrArg (rotate r) (rotate_one x))

lemma rotate_eq_iff {r s : ℝ} {x : Sphere 1} :
    rotate r x = rotate s x ↔ ∃ n : ℤ, r = s+n := by
  constructor
  · intro h
    have he := congrArg Spin.phase h
    rw [phase_rotate,phase_rotate,mul_left_inj] at he
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp he
    refine ⟨n,mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) ?_⟩
    rw [mul_add,mul_comm (2*π) (n:ℝ)]
    exact hn
  · rintro ⟨n,rfl⟩
    rw [rotate_add,rotate_int]

lemma rotate_surjective (x : Sphere 1) : Surjective (fun r => rotate r x) := by
  intro y
  obtain ⟨r,hr⟩ := Circle.exp_surjective (Spin.phase y / Spin.phase x)
  refine ⟨r/(2*π),?_⟩
  change rotate (r/(2*π)) x = y
  rw [rotate,mul_div_cancel₀ _ (show (2:ℝ)*π ≠ 0 by positivity),hr,
    div_mul_cancel,Spin.vector_phase]

lemma phase_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ Spin.phase := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Spin.plane.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin⟩
  exact Spin.unit_smooth.codRestrict_sphere (fun x => (Spin.phase x).property)

lemma vector_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ Spin.vector := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Spin.plane.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin⟩
  let : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  exact (Spin.plane.symm.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
    (fun x => (Spin.vector x).property)

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ A H} {r : M → ℝ} {f : M → Sphere 1}

theorem rotate_smoothAt {z : M} (hr : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ r z)
    (hf : ContMDiffAt I (𝓡 1) ∞ f z) :
    ContMDiffAt I (𝓡 1) ∞ (fun y => rotate (r y) (f y)) z := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => 2*π*x) := by fun_prop
  have he : ContMDiffAt I (𝓡 1) ∞ (fun y => Circle.exp (2*π*r y)) z :=
    (contMDiff_circleExp _).comp z ((h.contMDiff _).comp z hr)
  exact (vector_smooth _).comp z (he.mul ((phase_smooth _).comp z hf))

theorem rotate_smooth (hr : ContMDiff I 𝓘(ℝ,ℝ) ∞ r) (hf : ContMDiff I (𝓡 1) ∞ f) :
    ContMDiff I (𝓡 1) ∞ (fun y => rotate (r y) (f y)) :=
  fun z => rotate_smoothAt (hr z) (hf z)

end TwoLink.External.Curve
