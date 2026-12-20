module

public import TwoLink.External.Sphere
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Maps from lower-dimensional spheres are nullhomotopic

Extend the map in Euclidean coordinates, smooth the extension and
translate by an arbitrarily small vector outside its range. Radial
projection provides an extension over the ball of a map homotopic
to the original one.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Topology Metric
open scoped unitInterval ContDiff

namespace SphereNull

variable {n k : ℕ}

theorem approx (h : n < k) (f : C(Sphere n,Sphere k)) :
    ∃ g : C(E (n+1),E (k+1)), (∀ x, g x ≠ 0) ∧
      ∀ x : Sphere n, dist (g x) (f x).val < 1 := by
  let e := EuclideanSpace.equiv (Fin (k+1)) ℝ
  let a : C(Sphere n, Fin (k+1) → ℝ) :=
    ⟨fun x => e (f x).val,e.continuous.comp f.continuous.subtypeVal⟩
  obtain ⟨b,hb⟩ := ContinuousMap.exists_extension' isClosed_sphere.isClosedEmbedding_subtypeVal a
  let F := e.symm ∘ b
  have hF : Continuous F := e.symm.continuous.comp b.continuous
  have he (x : Sphere n) : F x.val = (f x).val := by
    change e.symm ((b ∘ Subtype.val) x) = _
    rw [hb]
    exact e.symm_apply_apply _
  obtain ⟨u,hu,hu',_⟩ := hF.exists_contDiff_approx 1
    (continuous_const (y := (1:ℝ) / 2)) (fun x => by norm_num)
  have hd : Dense (range u)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply (hu.differentiable (by simp)).dimH_range_le.trans_lt
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ h
  obtain ⟨v,hv,hv'⟩ := hd.exists_dist_lt 0 (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨fun z => u z - v,hu.continuous.sub continuous_const⟩,
    fun x => sub_ne_zero.mpr fun hx => hv ⟨x,hx⟩,fun x => ?_⟩
  change dist (u x.val - v) (f x).val < 1
  rw [← he x]
  apply (dist_triangle _ (u x.val) _).trans_lt
  rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  rw [dist_zero_left] at hv'
  linarith [hu' x.val]

def radial {X : Type} [TopologicalSpace X] {f : X → E (k+1)} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : C(X,Sphere k) := by
  have hh (x : X) : ‖f x‖⁻¹ • f x ∈ sphere (0 : E (k+1)) 1 := by
    simp [norm_smul,h x]
  exact ⟨fun x => ⟨_,hh x⟩,((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul hf).subtype_mk _⟩

lemma close {x : Sphere k} {y : E (k+1)} (hy : dist y x.val < 1) (r : I) :
    x.val + (r : ℝ) • (y - x.val) ≠ 0 := by
  intro he
  have hx : ‖x.val‖ = 1 := by simp
  have e : (r : ℝ) • (y - x.val) = -x.val := eq_neg_of_add_eq_zero_right he
  have hh : ‖(r : ℝ) • (y - x.val)‖ ≤ ‖y - x.val‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) r.property.2
  rw [e,norm_neg,hx] at hh
  rw [dist_eq_norm] at hy
  exact (not_lt_of_ge hh) hy

end SphereNull

open SphereNull

theorem sphere_null {n k : ℕ} (h : n < k) (f : C(Sphere n,Sphere k)) :
    ∃ p : Sphere k, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere n) p) := by
  obtain ⟨g,hg,hg'⟩ := approx h f
  let r := radial g.continuous hg
  let F (z : I × Sphere n) := (f z.2).val + (z.1 : ℝ) • (g z.2.val - (f z.2).val)
  have hc : Continuous F := by unfold F; fun_prop
  let G := radial hc (fun z => close (hg' z.2) z.1)
  let mid := r.comp (⟨Subtype.val,continuous_subtypeVal⟩ : C(Sphere n,E (n+1)))
  have h₁ : ContinuousMap.Homotopic f mid := by
    refine ⟨⟨G,fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩⟩
    · change ‖F (0,x)‖⁻¹ • F (0,x) = _
      simp [F]
    · change ‖F (1,x)‖⁻¹ • F (1,x) = ‖g x.val‖⁻¹ • g x.val
      simp [F]
  let q : C(I × Sphere n,E (n+1)) :=
    ⟨fun z => (1 - (z.1 : ℝ)) • z.2.val,by fun_prop⟩
  refine ⟨r 0,h₁.trans ⟨⟨r.comp q,?_,?_⟩⟩⟩
  · intro x
    change r ((1 - ((0:I) : ℝ)) • x.val) = r x.val
    simp
  · intro x
    change r ((1 - ((1:I) : ℝ)) • x.val) = r 0
    simp

theorem sphere_two_four_null (f : C(Sphere 2,Sphere 4)) :
    ∃ p, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere 2) p) :=
  sphere_null (by decide) f

end TwoLink.External
