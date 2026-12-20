module

public import TwoLink.External.FrameProduct
public import TwoLink.External.FrameStable

/-!
# Product tubes compatible with the stabilized ambient frame

Use the derivative along the circle to select a normal reparametrization
of the product tube. The stabilized coframe in these new coordinates
extends through the two-dimensional disk without a singularity.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Product

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

abbrev FrameSpace (k : ℕ) := E (5+k) × ℝ

variable {m n k : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    {g : P m n → Y} (T : Stable (I m n) g k)

def matrix (z : P m n) : W m n k →L[ℝ] FrameSpace k :=
  (((T.basis z).symm.toContinuousLinearMap).prodMap
    (ContinuousLinearMap.id ℝ ℝ)).comp (basis g k z)

lemma matrix_injective (hg : IsSmoothEmbedding (I m n) (𝓡 5) ∞ g) (z : P m n) :
    Injective (matrix T z) :=
  ((T.basis z).symm.injective.prodMap injective_id).comp (basis_injective hg k z)

def frameMatrix (p : Y) (z : P m n) : FrameSpace k →L[ℝ] Target k :=
  ((stabilizedCoord k p (g z)).comp (T.basis z).toContinuousLinearMap).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

variable [IsManifold (𝓡 5) ∞ Y]

lemma frameMatrix_invertible {z : P m n} {p : Y} (hp : g z ∈ (chart p).source) :
    (frameMatrix T p z).IsInvertible := by
  have h : Bijective (frameMatrix T p z) :=
    ((stable_bijective k hp).comp (T.basis z).bijective).prodMap bijective_id
  exact ⟨ContinuousLinearEquiv.ofBijective (frameMatrix T p z)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩

lemma matrix_smooth (hg : ContMDiff (I m n) (𝓡 5) ∞ g) :
    ContMDiff (I m n) 𝓘(ℝ,W m n k →L[ℝ] FrameSpace k) ∞ (matrix T) := by
  intro z
  let p := g z
  have hp : g z ∈ (chart p).source := mem_chart_source _ _
  have hs : ContMDiffAt (I m n) 𝓘(ℝ,FrameSpace k →L[ℝ] Target k) ∞ (frameMatrix T p) z :=
    (T.smooth p z hp).clm_prodMap contMDiffAt_const
  have hi := (frameMatrix_invertible T hp).contDiffAt_map_inverse.contMDiffAt.comp z hs
  apply (hi.clm_comp (basis_smooth hg hp k)).congr_of_eventuallyEq
  filter_upwards [(hg z).continuousAt.eventually ((chart p).open_source.mem_nhds hp)] with y hy
  apply ContinuousLinearMap.ext
  intro w
  symm
  apply (frameMatrix_invertible T hy).inverse_apply_eq.mpr
  refine Prod.ext ?_ rfl
  change stabilizedCoord k p (g y) (basis g k y w).1 =
    stabilizedCoord k p (g y) (T.basis y ((T.basis y).symm (basis g k y w).1))
  rw [(T.basis y).apply_symm_apply]

section Circle

variable {e : P 1 4 → Y} (R : Stable (I 1 4) e k)

/-- The stabilized coframe in tubular coordinates admits a smooth
invertible extension on the normal disk of the new surgery core. -/
def Matched : Prop :=
  ∃ B : E 2 → W 1 4 k →L[ℝ] FrameSpace k, ContDiff ℝ ∞ B ∧
    (∀ z, (B z).IsInvertible) ∧ ∀ x : Sphere 1, B x.val = matrix R (x,0)

omit [IsManifold (𝓡 5) ∞ Y] in
lemma derivative_twist (Q : Gauge) (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (x : Sphere 1) (a : E 2) (v : E 4) :
    derivative (e ∘ Q.twist) (x,0) (a,v) =
      derivative e (Q.twist (x,0)) (a,Q.map x v) := by
  unfold derivative
  rw [ContinuousLinearMap.comp_apply,mfderiv_comp_apply _
    ((he _).mdifferentiableAt (by simp))
    ((Q.twist_smooth _).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (I 1 4) (𝓡 5) e (Q.twist (x,0)))
    (Q.derivative x (tangent x a) v)

omit [IsManifold (𝓡 5) ∞ Y] in
lemma matrix_twist (Q : Gauge) (he : ContMDiff (I 1 4) (𝓡 5) ∞ e)
    (x : Sphere 1) (u : E 2 × E k) (v : E 4) :
    matrix (R.comp Q.twist_smooth) (x,0) (u,v) = matrix R (x,0) (u,Q.map x v) := by
  refine Eq.trans ?_ (congrArg (fun z => matrix R z (u,Q.map x v)) (Q.core x))
  refine Prod.ext ?_ rfl
  exact congrArg (fun w => (R.basis (Q.twist (x,0))).symm (w,u.2))
    (derivative_twist Q he x u.1 v)

theorem matching_twist (he : IsSmoothEmbedding (I 1 4) (𝓡 5) ∞ e) :
    ∃ Q : Gauge, Matched (R.comp Q.twist_smooth) := by
  let A (x : Sphere 1) := matrix R (x,0)
  have hA : Smooth A :=
    (matrix_smooth R he.contMDiff).comp (contMDiff_id.prodMk contMDiff_const)
  have hi (x) : Injective (A x) := matrix_injective R he _
  have hd : Module.finrank ℝ (FrameSpace k) = Module.finrank ℝ (E 2 × E k) + 4 := by
    simp only [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  obtain ⟨q,hq,hqi,B,hB,hBi,hp⟩ := Match.fit hd hA hi
  let Q : Gauge := ⟨q,hq,hqi⟩
  refine ⟨Q,B,hB,fun z => Match.invertible ?_ (hBi z),?_⟩
  · rw [hd,Module.finrank_prod,finrank_euclideanSpace_fin]
  · intro x
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    exact (hp x u v).trans (matrix_twist R Q he.contMDiff x u v).symm

end Circle

/-- A stable tangent frame defined only on an open part of the ambient
manifold. -/
abbrev StableOn (U : TopologicalSpace.Opens Y) (k : ℕ) :=
  Stable (𝓡 5) (Subtype.val : U → Y) k

namespace StableOn

variable {U : TopologicalSpace.Opens Y} (R : StableOn U k)

def along {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ A H} {f : M → Y} (hf : ContMDiff J (𝓡 5) ∞ f)
    (hu : ∀ x, f x ∈ U) : Stable J f k := by
  let h : M → U := fun x => ⟨f x,hu x⟩
  have hh : ContMDiff J (𝓡 5) ∞ h := by
    intro x
    apply (ContMDiffAt.iff_comp_isImmersionAt (φ := (Subtype.val : U → Y))
      (IsImmersionAt.of_opens U (hu x))).mpr
    exact ⟨(hf.continuous.subtype_mk _).continuousAt,hf x⟩
  exact R.comp hh

/-- A product tube with its twist chosen so that the stabilized
ambient frame extends over the new disk in the surgery coordinates. -/
theorem matched_tube [T2Space Y] {f : Sphere 1 → Y}
    (hf : IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ f) {W : Set Y}
    (ho : IsOpen W) (hsub : W ⊆ U) (hu : ∀ x, f x ∈ W) :
    ∃ (e : P 1 4 → Y) (he : IsSmoothEmbedding (I 1 4) (𝓡 5) ∞ e)
      (hw : ∀ z, e z ∈ W), (∀ x, e (x,0) = f x) ∧
      Matched (R.along he.contMDiff (fun z => hsub (hw z))) := by
  obtain ⟨g,hg,hc,hw⟩ := circle_tube_of_stable hf
    (R.along hf.contMDiff (fun x => hsub (hu x))) ho hu
  obtain ⟨Q,hQ⟩ := matching_twist (R.along hg.contMDiff (fun z => hsub (hw z))) hg
  exact ⟨g ∘ Q.twist,Q.embedding hg,fun z => hw _,fun x => (congrArg g (Q.core x)).trans (hc x),hQ⟩

end StableOn

end TwoLink.External.FrameTube.Product
