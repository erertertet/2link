module

public import TwoLink.External.FrameGauge

/-!
# The derivative in stabilized product coordinates

For a product parametrization of a tube, normalize the ambient vector
in the first factor and retain its radial differential separately.
The resulting matrix has ordinary Euclidean entries in all target
charts and depends smoothly on the point of the tube.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Product

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

abbrev P (m n : ℕ) := Sphere m × E n
abbrev I (m n : ℕ) := (𝓡 m).prod (𝓡 n)
abbrev V (m n : ℕ) := E (m+1) × E n

variable {m n k : ℕ}

local instance : Fact (Module.finrank ℝ (E (m+1)) = m + 1) := ⟨finrank_euclideanSpace_fin⟩

def includePoint (z : P m n) : V m n := (z.1.val,z.2)

def project (u : V m n) : P m n := (angle u.1,u.2)

@[simp] lemma project_val (z : P m n) : project (includePoint z) = z := by
  simp [project,includePoint]

lemma include_smooth :
    ContMDiff (I m n) 𝓘(ℝ,V m n) ∞ (includePoint (m := m) (n := n)) := by
  have h : ContMDiff (I m n) (𝓡 m) ∞ (Prod.fst : P m n → Sphere m) := contMDiff_fst
  exact (contMDiff_coe_sphere.comp h).prodMk_space contMDiff_snd

lemma project_smooth (z : P m n) :
    ContMDiffAt 𝓘(ℝ,V m n) (I m n) ∞ project (includePoint z) := by
  let A := ContinuousLinearMap.fst ℝ (E (m+1)) (E n)
  let B := ContinuousLinearMap.snd ℝ (E (m+1)) (E n)
  exact ((angle_smooth (sphere_nonzero z.1)).comp (includePoint z) A.contDiff.contDiffAt.contMDiffAt).prodMk
    B.contDiff.contDiffAt.contMDiffAt

def vector (z : P m n) : V m n →L[ℝ] TangentSpace (I m n) z :=
  (tangent z.1).prodMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.2).symm.toContinuousLinearMap

lemma project_deriv (z : P m n) (v : V m n) :
    mfderiv 𝓘(ℝ,V m n) (I m n) project (includePoint z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (includePoint z)).symm v) =
      vector z v := by
  let A := ContinuousLinearMap.fst ℝ (E (m+1)) (E n)
  let B := ContinuousLinearMap.snd ℝ (E (m+1)) (E n)
  have ha := (angle_smooth (sphere_nonzero z.1)).mdifferentiableAt (by simp)
  have h : MDifferentiableAt 𝓘(ℝ,V m n) (𝓡 m) (angle ∘ A) (includePoint z) :=
    ha.comp (includePoint z) (f := A) A.differentiableAt.mdifferentiableAt
  have he := mfderiv_prodMk (g := B) h B.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp (includePoint z) (f := A) ha A.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,mfderiv_eq_fderiv,A.fderiv,B.fderiv] at he
  exact DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (includePoint z)).symm v)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]

def derivative (g : P m n → Y) (z : P m n) : V m n →L[ℝ] TangentSpace (𝓡 5) (g z) :=
  (mfderiv (I m n) (𝓡 5) g z).comp (vector z)

def expression (g : P m n → Y) (p : Y) (z : P m n) : V m n →L[ℝ] E 5 :=
  fderiv ℝ ((chart p ∘ g) ∘ project) (includePoint z)

variable [IsManifold (𝓡 5) ∞ Y] {p : Y} {g : P m n → Y} {z : P m n}

lemma expression_apply (hg : ContMDiff (I m n) (𝓡 5) ∞ g)
    (hp : g z ∈ (chart p).source) (v : V m n) :
    expression g p z v = coord p (g z) (derivative g z v) := by
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (g z) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp)
  have he := mvfderiv_comp_apply_of_eq (includePoint z)
    ((hc.comp z (hg z)).mdifferentiableAt (by simp))
    ((project_smooth z).mdifferentiableAt (by simp))
    (project_val z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (includePoint z)).symm v)
  rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,project_deriv] at he
  exact he.trans (mvfderiv_comp_apply z (hc.mdifferentiableAt (by simp))
    ((hg z).mdifferentiableAt (by simp)) (vector z v))

lemma expression_smooth (hg : ContMDiff (I m n) (𝓡 5) ∞ g) (hp : g z ∈ (chart p).source) :
    ContMDiffAt (I m n) 𝓘(ℝ,V m n →L[ℝ] E 5) ∞ (expression g p) z := by
  have hc : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart p) (g z) :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hp)
  have hd : ContMDiffAt (I m n) (𝓡 5) ∞ (chart p ∘ g) (project (includePoint z)) := by
    rw [project_val]
    exact hc.comp _ (hg z)
  have h := contMDiffAt_iff_contDiffAt.mp (hd.comp (includePoint z) (project_smooth z))
  exact (h.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp z (include_smooth z)

lemma clm_pair {A H M D F G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ A H}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : M}
    {f : M → D →L[ℝ] F} {h : M → D →L[ℝ] G}
    (hf : ContMDiffAt J 𝓘(ℝ,D →L[ℝ] F) ∞ f x)
    (hh : ContMDiffAt J 𝓘(ℝ,D →L[ℝ] G) ∞ h x) :
    ContMDiffAt J 𝓘(ℝ,D →L[ℝ] (F × G)) ∞ (fun y => (f y).prod (h y)) x :=
  (hf.clm_prodMap hh).clm_comp (contMDiffAt_const
    (c := (ContinuousLinearMap.id ℝ D).prod (ContinuousLinearMap.id ℝ D)))

abbrev W (m n k : ℕ) := (E (m+1) × E k) × E n
abbrev Fiber (y : Y) (k : ℕ) := (TangentSpace (𝓡 5) y × E k) × ℝ
abbrev Target (k : ℕ) := (E 5 × E k) × ℝ

def angular (m n k : ℕ) : W m n k →L[ℝ] E (m+1) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

def middle (m n k : ℕ) : W m n k →L[ℝ] E k :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

def horiz (m n k : ℕ) : W m n k →L[ℝ] V m n :=
  (angular m n k).prod (ContinuousLinearMap.snd ℝ _ _)

def basis (g : P m n → Y) (k : ℕ) (z : P m n) : W m n k →L[ℝ] Fiber (g z) k :=
  (((derivative g z).comp (horiz m n k)).prod (middle m n k)).prod
    ((radius z.1).comp (angular m n k))

def coordinates (p y : Y) (k : ℕ) : Fiber y k →L[ℝ] Target k :=
  (stabilizedCoord k p y).prodMap (ContinuousLinearMap.id ℝ ℝ)

lemma basis_smooth (hg : ContMDiff (I m n) (𝓡 5) ∞ g)
    (hp : g z ∈ (chart p).source) (k : ℕ) :
    ContMDiffAt (I m n) 𝓘(ℝ,W m n k →L[ℝ] Target k) ∞
      (fun y => (coordinates p (g y) k).comp (basis g k y)) z := by
  have h₁ := (expression_smooth hg hp).clm_comp (contMDiffAt_const (c := horiz m n k))
  have h₂ := clm_pair h₁ (contMDiffAt_const (c := middle m n k))
  have h₃ : ContMDiffAt (I m n) 𝓘(ℝ,E (m+1) →L[ℝ] ℝ) ∞ (radius ∘ Prod.fst) z :=
    (radius_smooth.comp contMDiff_fst) z
  apply (clm_pair h₂ (h₃.clm_comp (contMDiffAt_const (c := angular m n k)))).congr_of_eventuallyEq
  filter_upwards [(hg z).continuousAt.eventually ((chart p).open_source.mem_nhds hp)] with y hy
  apply ContinuousLinearMap.ext
  intro w
  exact Prod.ext (Prod.ext (expression_apply hg hy (horiz m n k w)).symm rfl) rfl

omit [IsManifold (𝓡 5) ∞ Y] in
lemma basis_injective (hg : IsSmoothEmbedding (I m n) (𝓡 5) ∞ g) (k : ℕ) (z : P m n) :
    Injective (basis g k z) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
  have he : derivative g z (a,c) = derivative g z (a',c') :=
    congrArg Prod.fst (congrArg Prod.fst h)
  have ht : vector z (a,c) = vector z (a',c') :=
    (hg.isImmersion.isImmersionAt z).mfderiv_injective (by simp) he
  have ha : tangent z.1 a = tangent z.1 a' := congrArg Prod.fst ht
  have hr : radius z.1 a = radius z.1 a' := congrArg Prod.snd h
  have hb : b = b' := congrArg Prod.snd (congrArg Prod.fst h)
  have hc : c = c' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.2).symm.injective
    (congrArg Prod.snd ht)
  exact Prod.ext (Prod.ext (tangent_radius_inj z.1 (Prod.ext ha hr)) hb) hc

end TwoLink.External.FrameTube.Product
