module

public import TwoLink.External.ParamGraph

/-!
# Radial collars tracing the normal graph isotopy

The direction changes only on a compact annulus. The radius is
preserved, so the levelwise immersion and injectivity suffice.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold SurgerySpace Real FrameTube
open scoped ContDiff Topology Manifold

variable {m : ℕ} {L : TwoLink m} {k : Fin m → Param}

def time (r : ℝ) := smoothTransition (8*r-5)

lemma time_mem (r : ℝ) : time r ∈ times :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma time_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ time :=
  transition.comp (contMDiff_iff_contDiff.mpr (show ContDiff ℝ ∞ (fun r : ℝ => 8*r-5) by
    fun_prop))

structure Shell (L : TwoLink m) (k : Fin m → Param) where
  T : ProductTube L
  smooth : ∀ i, IsSmoothEmbedding (Model 2 1) (𝓡 4) ∞ (T.tubeMap i)
  path : ∀ i, Isotopy (k i)

namespace Shell

variable (S : Shell L k) (i : Fin m)

def move (p : Sphere 2 × ℝ) : Sphere 4 := S.T.tubeMap i ((S.path i).f (p.1,time p.2))

lemma move_smooth : ContMDiff (M 2) (𝓡 4) ∞ (S.move i) :=
  (S.smooth i).contMDiff.comp ((S.path i).smooth.comp
    (contMDiff_fst.prodMk (time_smooth.comp contMDiff_snd)))

lemma move_reg (x : Sphere 2) (t : ℝ) :
    Injective (mfderiv (𝓡 2) (𝓡 4) (fun y => S.move i (y,t)) x) := by
  let f (y : Sphere 2) := (S.path i).f (y,time t)
  have hf : ContMDiff (𝓡 2) (Model 2 1) ∞ f :=
    (S.path i).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  change Injective (mfderiv (𝓡 2) (𝓡 4) (S.T.tubeMap i ∘ f) x)
  rw [mfderiv_comp x (((S.smooth i).contMDiff _).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))]
  exact (((S.smooth i).isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
    ((S.path i).reg _ (time_mem t) x)

def f : E 3 → E 5 := Uncap.out ∘ levels (S.move i) ∘ Uncap.polar

lemma eval (x : E 3) : S.f i x = ‖x‖ • (S.move i (angle x,‖x‖)).val := rfl

lemma norm (x : E 3) : ‖S.f i x‖ = ‖x‖ := by simp [S.eval,norm_smul]

lemma direction (x : E 3) (hx : x ≠ 0) : angle (S.f i x) = S.move i (angle x,‖x‖) :=
  Uncap.angle_smul _ (norm_pos_iff.mpr hx)

lemma dimensions {i j : Fin m} {x y : E 3} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : S.f i x = S.f j y) : i = j ∧ x = y := by
  have hr : ‖x‖ = ‖y‖ := by rw [← S.norm i,he,S.norm]
  have hh : S.move i (angle x,‖x‖) = S.move j (angle y,‖x‖) := by
    rw [← S.direction i x hx,he,S.direction j y hy,hr]
  have hij : i = j := congrArg (fun z => z.1.1) (S.T.inj hh)
  subst j
  have ha := (S.path i).inj _ (time_mem ‖x‖) ((S.T.tubeOpen i).injective hh)
  have hp : Uncap.polar x = Uncap.polar y := Prod.ext ha hr
  exact ⟨rfl,(Uncap.out_polar hx).symm.trans ((congrArg Uncap.out hp).trans
    (Uncap.out_polar hy))⟩

lemma regular {x : E 3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (S.f i) x ∧ Injective (fderiv ℝ (S.f i) x) := by
  have : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have ho : ContMDiff (M 4) (𝓡 5) ∞ (Uncap.out (n := 4)) :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  have hl : ContMDiff (M 2) (M 4) ∞ (levels (S.move i)) := (S.move_smooth i).prodMk contMDiff_snd
  have hr : IsDiffImmersionAt (M 2) (M 4) (levels (S.move i)) (Uncap.polar x) :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((level_deriv (S.move_smooth i (Uncap.polar x))).mpr (S.move_reg i _ _))
  exact ⟨contMDiffAt_iff_contDiffAt.mp ((ho _).comp x ((hl _).comp x (Uncap.polar_smooth hx))),
    Uncap.injective_of_immersion
      ((Uncap.out_regular (levels (S.move i) (Uncap.polar x)) (norm_pos_iff.mpr hx)).comp
        (f := levels (S.move i) ∘ Uncap.polar) (hr.comp (Uncap.polar_regular hx)))⟩

lemma ray (x : Sphere 2) {r : ℝ} (hr : 0 < r) :
    S.f i (r • x.val) = r • (S.move i (x,r)).val := by
  simp [S.eval,Uncap.angle_smul x hr,norm_smul,abs_of_pos hr]

lemma start (x : Sphere 2) {r : ℝ} (hr : 0 < r) (h : r ≤ 5/8) :
    S.f i (r • x.val) = r • (L.component i (k i x)).val := by
  have ht : time r = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have hz (p) : S.T.tubeMap i (p,0) = L.component i p := S.T.zero i p
  rw [S.ray i x hr]
  simp only [move,ht,(S.path i).first,hz]

lemma finish (x : Sphere 2) {r : ℝ} (hr : 3/4 ≤ r) :
    S.f i (r • x.val) = r • (L.component i x).val := by
  have ht : time r = 1 := smoothTransition.one_of_one_le (by linarith)
  have hz (p) : S.T.tubeMap i (p,0) = L.component i p := S.T.zero i p
  rw [S.ray i x (by linarith : 0 < r)]
  simp only [move,ht,(S.path i).last,hz]

end Shell
end TwoLink.External.Param
