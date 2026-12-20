module

public import TwoLink.External.CurveMotion
public import TwoLink.External.CurvePause

/-!
# Smooth curves, tube coordinates, and a height function

To verify that a parameterization is regular it suffices to find one
smooth real function on the surface whose derivative along it is
positive. In a tube, the signed height minus squared distance in the
base has vertical derivative one.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Filter Topology Function Metric Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]

def RegularAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t ∧ Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) γ t)

namespace RegularAt

variable {γ η : ℝ → X} {t : ℝ}

lemma congr (h : RegularAt γ t) (he : η =ᶠ[𝓝 t] γ) : RegularAt η t := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp h.2

lemma of_deriv {f : X → ℝ} (hs : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t)
    (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f (γ t)) (hd : 0 < deriv (f ∘ γ) t) :
    RegularAt γ t := by
  have hi : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (f ∘ γ) t) := by
    have he := ((contMDiffAt_iff_contDiffAt.mp (hf.comp t hs)).differentiableAt
      (by simp)).hasDerivAt.hasFDerivAt.fderiv
    rw [mfderiv_eq_fderiv,he]
    have hi : Injective (ContinuousLinearMap.toSpanSingleton ℝ (deriv (f ∘ γ) t)) := by
      intro a b h
      exact mul_right_cancel₀ hd.ne' h
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))).symm.injective.comp
      (hi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective)
  rw [mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
  exact ⟨hs,fun _ _ he => hi (congrArg (mfderiv (𝓡 2) 𝓘(ℝ,ℝ) f (γ t)) he)⟩

lemma move (h : RegularAt γ t) (A : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X) : RegularAt (A ∘ γ) t := by
  refine ⟨(A.contMDiff_toFun _).comp t h.1,?_⟩
  rw [mfderiv_comp (g := (A : X → X)) t ((A.contMDiff_toFun _).mdifferentiableAt (by simp))
    (h.1.mdifferentiableAt (by simp))]
  exact ((A.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp h.2

end RegularAt

namespace Tube

abbrev model := (𝓡 1).prod 𝓘(ℝ,ℝ)

def Smooth (T : Tube X) := IsLocalDiffeomorph model (𝓡 2) ∞ T.map

variable {T : Tube X} {x : X}

lemma Smooth.coord (h : T.Smooth) (hx : x ∈ range T.map) :
    ContMDiffAt (𝓡 2) model ∞ T.coord.symm x := by
  obtain ⟨p,rfl⟩ := hx
  apply (h p).contMDiffAt_localInverse.congr_of_eventuallyEq
  filter_upwards [T.emb.isOpen_range.mem_nhds (mem_range_self p),
    (h p).localInverse_eventuallyEq_right] with z hz he
  exact T.emb.injective ((T.coord_right hz).trans he.symm)

def base (T : Tube X) (x : X) := (T.coord.symm x).1

omit [ChartedSpace (E 2) X] in
lemma base_map (a : Sphere 1) (t : ℝ) : T.base (T.map (a,t)) = a :=
  congrArg Prod.fst (T.coord_left _)

lemma Smooth.base (h : T.Smooth) (hx : x ∈ range T.map) :
    ContMDiffAt (𝓡 2) (𝓡 1) ∞ T.base x := (h.coord hx).fst

lemma Smooth.scalar (h : T.Smooth) (hx : x ∈ range T.map) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ T.scalar x := (h.coord hx).snd

lemma Smooth.fibre (h : T.Smooth) (a : Sphere 1) (t : ℝ) :
    RegularAt (fun s => T.map (a,s)) t := by
  apply RegularAt.of_deriv
    ((h (a,t)).contMDiffAt.comp t (contMDiffAt_const.prodMk contMDiffAt_id))
    (h.scalar (mem_range_self _))
  change 0 < deriv (fun s => T.scalar (T.map (a,s))) t
  simp_rw [scalar_map]
  simp

def height (T : Tube X) (b : Sphere 1) (x : X) := T.scalar x - (dist (T.base x) b)^2

omit [ChartedSpace (E 2) X] in
lemma height_map (b a : Sphere 1) (t : ℝ) :
    T.height b (T.map (a,t)) = t - (dist a b)^2 := by rw [height,scalar_map,base_map]

lemma Smooth.height (h : T.Smooth) (b : Sphere 1) (hx : x ∈ range T.map) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (T.height b) x := by
  let : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,E 2) ∞ (fun z => (T.base z).val - b.val) x :=
    ((contMDiff_coe_sphere _).comp x (h.base hx)).sub contMDiffAt_const
  have he : T.height b = fun z => T.scalar z - ‖(T.base z).val - b.val‖^2 := by
    funext z
    rw [Tube.height,Subtype.dist_eq,dist_eq_norm]
  rw [he]
  exact (h.scalar hx).sub (((contDiff_norm_sq ℝ).contMDiff _).comp x hc)

end Tube
end TwoLink.External.Curve
