module

public import TwoLink.External.ParamAnchor

/-!
# Projective changes on all components of a slice

Precompose each disk with its radial extension and shrink the resulting
slice to half size. We keep the exact collar agreement up to the new
radius for the subsequent gluing.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold
open scoped ContDiff Topology Manifold

variable {m : ℕ} {L : TwoLink m} {h : Fin m → Param}

lemma fill_map (A : Linear) : MapsTo (fill A) (closedBall 0 1) (closedBall 0 1) :=
  fun x hx => mem_closedBall_zero_iff.mpr ((fill_norm A x).trans (mem_closedBall_zero_iff.mp hx))

def project (A : Fin m → Linear) (D : SliceDisks (changeParam L h)) :
    SliceDisks (changeParam L (fun i => (projective (A i)).trans (h i))) where
  disk i := D.disk i ∘ fill (A i)
  smooth i x hx := (D.smooth i _ (fill_map _ hx)).comp x (fill_smooth _).contDiffAt
  immersion i x hx := by
    rw [fderiv_comp _ ((D.smooth i _ (fill_map (A i) hx)).differentiableAt (by simp))
      ((fill_smooth (A i)).differentiable (by simp) x)]
    exact (D.immersion i _ (fill_map _ hx)).comp (fill_reg _ _)
  inj i := (D.inj i).comp (fill_inj _).injOn (fill_map _)
  inside i := (D.inside i).comp fun x hx => mem_ball_zero_iff.mpr
    ((fill_norm _ x).trans_lt (mem_ball_zero_iff.mp hx))
  disjoint i j hij := (D.disjoint hij).mono
    (by rintro _ ⟨x,hx,rfl⟩;exact ⟨_,fill_map (A i) hx,rfl⟩)
    (by rintro _ ⟨x,hx,rfl⟩;exact ⟨_,fill_map (A j) hx,rfl⟩)
  collar := by
    obtain ⟨a,ha,hb,he⟩ := D.collar
    refine ⟨max a (1/2),lt_max_of_lt_left ha,max_lt hb (by norm_num),?_⟩
    intro i x r hr
    rw [comp_apply,collar (A i) x ((le_max_right _ _).trans hr.1),
      he i _ r ⟨(le_max_left _ _).trans hr.1,hr.2⟩]
    rfl

namespace Inner

variable (D : SliceDisks L) (i : Fin m)

def f (x : E 3) := (1/2:ℝ) • D.disk i ((2:ℝ) • x)

lemma twice (x : E 3) : ‖(2:ℝ) • x‖ = 2*‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma mem {x : E 3} (hx : ‖x‖ ≤ 1/2) : (2:ℝ) • x ∈ closedBall 0 1 :=
  mem_closedBall_zero_iff.mpr (by rw [twice];linarith)

lemma small {x : E 3} (hx : ‖x‖ < 1/2) : ‖f D i x‖ < 1/2 := by
  have h := mem_ball_zero_iff.mp (D.inside i
    (mem_ball_zero_iff.mpr (by rw [twice];linarith : ‖(2:ℝ) • x‖ < 1)))
  rw [f,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

lemma regular {x : E 3} (hx : ‖x‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ (f D i) x ∧ Injective (fderiv ℝ (f D i) x) := by
  have hs : ContDiffAt ℝ ∞ (fun y : E 3 => (2:ℝ) • y) x := by fun_prop
  exact ⟨(contDiffAt_const (c := (1/2:ℝ))).smul ((D.smooth i _ (mem hx)).comp x hs),
    Uncap.injective_of_immersion ((Uncap.scale_regular (r := (1/2:ℝ)) (by norm_num) _).comp
      ((Uncap.immersion_of_injective (D.immersion i _ (mem hx))).comp
        (Uncap.scale_regular (r := (2:ℝ)) (by norm_num) x)))⟩

lemma unique {i j : Fin m} {x y : E 3} (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2)
    (he : f D i x = f D j y) : i = j ∧ x = y := by
  have hd : D.disk i ((2:ℝ) • x) = D.disk j ((2:ℝ) • y) :=
    smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) he
  have hij : i = j := by
    by_contra h
    exact disjoint_left.mp (D.disjoint h) ⟨_,mem hx,rfl⟩ ⟨_,mem hy,hd.symm⟩
  subst j
  exact ⟨rfl,smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
    (D.inj i (mem hx) (mem hy) hd)⟩

lemma rim :
    ∀ᶠ r in 𝓝 (1/2:ℝ), r ≤ 1/2 → ∀ x : Sphere 2,
      f D i (r • x.val) = r • (L.component i x).val := by
  obtain ⟨a,_,ha,h⟩ := D.collar
  filter_upwards [lt_mem_nhds (by linarith : a/2 < 1/2)] with r hr h' x
  rw [f,smul_smul,h i x (2*r) ⟨by linarith,by linarith⟩,smul_smul]
  congr 1
  ring

end Inner
end TwoLink.External.Param
