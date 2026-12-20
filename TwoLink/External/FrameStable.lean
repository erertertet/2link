module

public import TwoLink.External.FrameSphere
public import TwoLink.External.FrameRadius

/-!
# From stable tangent frames to framed surgery spheres

Add one line to the ambient frame, and use the sphere tangent space
plus that line as a trivial bundle. Completing this bundle together
with the original stabilizing summands leaves a smooth complementary
frame. Projection to the actual tangent bundle gives the required
transverse vectors.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  {k m : ℕ} {f : Sphere m → Y}

namespace Stable

variable (T : Stable (𝓡 m) f k)

def matrix (p : Y) (x : Sphere m) : E (5+k) →L[ℝ] (E 5 × E k) :=
  (stabilizedCoord k p (f x)).comp (T.basis x).toContinuousLinearMap

def column (f : Sphere m → Y) (x : Sphere m) : E (m+1) →L[ℝ] TangentSpace (𝓡 5) (f x) :=
  (mfderiv (𝓡 m) (𝓡 5) f x).comp (tangent x)

def represent (x : Sphere m) : (E (m+1) × E k) →L[ℝ] E (5+k) :=
  (T.basis x).symm.toContinuousLinearMap.comp
    ((column f x).prodMap (ContinuousLinearMap.id ℝ _))

def inclusion (x : Sphere m) : (E (m+1) × E k) →L[ℝ] (E (5+k) × ℝ) :=
  (T.represent x).prod ((radius x).comp (ContinuousLinearMap.fst ℝ _ _))

lemma inclusion_inj (hf : IsSmoothEmbedding (𝓡 m) (𝓡 5) ∞ f) (x : Sphere m) :
    Injective (T.inclusion x) := by
  intro v w h
  have h₁ : (T.basis x).symm (column f x v.1,v.2) =
      (T.basis x).symm (column f x w.1,w.2) := congrArg Prod.fst h
  have h₂ : radius x v.1 = radius x w.1 := congrArg Prod.snd h
  have he := (T.basis x).symm.injective h₁
  have hh : tangent x v.1 = tangent x w.1 :=
    hf.isImmersion.mfderiv_injective (by simp) x (congrArg Prod.fst he)
  have he₂ := congrArg Prod.snd he
  exact Prod.ext (tangent_radius_inj x (Prod.ext hh h₂)) he₂

variable [IsManifold (𝓡 5) ∞ Y]

lemma matrix_invertible {p : Y} {x : Sphere m} (hx : f x ∈ (chart p).source) :
    (T.matrix p x).IsInvertible := by
  have h : Bijective (T.matrix p x) :=
    (stable_bijective k hx).comp (T.basis x).bijective
  exact ⟨ContinuousLinearEquiv.ofBijective (T.matrix p x)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩

lemma represent_chart (hf : GP.Smooth f) {p : Y} {x : Sphere m} (hx : f x ∈ (chart p).source)
    (w : E (m+1) × E k) :
    T.represent x w = (T.matrix p x).inverse (tangentChart f p x w.1,w.2) := by
  symm
  apply (T.matrix_invertible hx).inverse_apply_eq.mpr
  change (_,_) = stabilizedCoord k p (f x)
    (T.basis x ((T.basis x).symm (column f x w.1,w.2)))
  rw [(T.basis x).apply_symm_apply]
  exact Prod.ext (tangent_chart_apply hf hx _) rfl

lemma represent_smooth (hf : GP.Smooth f) : Smooth T.represent := by
  intro x
  let p := f x
  have hx : f x ∈ (chart p).source := mem_chart_source _ _
  have hm : SmoothAt (fun z => (T.matrix p z).inverse) x :=
    (T.matrix_invertible hx).contDiffAt_map_inverse.contMDiffAt.comp x (T.smooth p x hx)
  apply smooth_clm
  intro w
  have h₁ := (tangent_chart_smooth hf hx).clm_apply
    (contMDiffAt_const (c := w.1))
  have h₂ := h₁.prodMk_space (contMDiffAt_const (c := w.2))
  apply (hm.clm_apply h₂).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt.eventually ((chart p).open_source.mem_nhds hx)] with z hz
  exact T.represent_chart hf hz w

lemma inclusion_smooth (hf : GP.Smooth f) : Smooth T.inclusion := by
  intro x
  apply smooth_clm
  intro w
  exact (((T.represent_smooth hf) x).clm_apply
    (contMDiffAt_const (c := w))).prodMk_space
      ((radius_smooth x).clm_apply (contMDiffAt_const (c := w.1)))


def project (C : Sphere m → E (5-m) →L[ℝ] (E (5+k) × ℝ)) (x : Sphere m) :
    E (5-m) →L[ℝ] TangentSpace (𝓡 5) (f x) :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((T.basis x).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (C x)))

omit [IsManifold (𝓡 5) ∞ Y] in
lemma project_smooth {C : Sphere m → E (5-m) →L[ℝ] (E (5+k) × ℝ)} (hC : Smooth C)
    {p : Y} {x : Sphere m} (hx : f x ∈ (chart p).source) :
    SmoothAt (fun z => (coord p (f z)).comp (T.project C z)) x := by
  apply smooth_clm
  intro v
  have h₁ : SmoothAt (fun z => (C z v).1) x :=
    (ContinuousLinearMap.fst ℝ (E (5+k)) ℝ).contDiff.contDiffAt.contMDiffAt.comp x
      ((hC x).clm_apply (contMDiffAt_const (c := v)))
  have h₂ := (T.smooth p x hx).clm_apply h₁
  exact (ContinuousLinearMap.fst ℝ (E 5) (E k)).contDiff.contDiffAt.contMDiffAt.comp x h₂

omit [IsManifold (𝓡 5) ∞ Y] in
lemma project_independent {C : Sphere m → E (5-m) →L[ℝ] (E (5+k) × ℝ)}
    (hi : ∀ x z u, T.inclusion x z + C x u = 0 → z = 0 ∧ u = 0)
    (x : Sphere m) (v : TangentSpace (𝓡 m) x) (u : E (5-m))
    (he : mfderiv (𝓡 m) (𝓡 5) f x v + T.project C x u = 0) :
    v = 0 ∧ u = 0 := by
  obtain ⟨w,hw⟩ := tangent_radius_surj x (v,-(C x u).2)
  have h₁ : tangent x w = v := congrArg Prod.fst hw
  have h₂ : radius x w = -(C x u).2 := congrArg Prod.snd hw
  let y := T.basis x (C x u).1
  have hy : column f x w + y.1 = 0 := by
    change mfderiv (𝓡 m) (𝓡 5) f x (tangent x w) + T.project C x u = 0
    rwa [h₁]
  have hz : T.inclusion x (w,-y.2) + C x u = 0 := by
    apply Prod.ext
    · change (T.basis x).symm (column f x w,-y.2) + (C x u).1 = 0
      apply (T.basis x).injective
      rw [map_add,(T.basis x).apply_symm_apply,map_zero]
      exact Prod.ext hy (neg_add_cancel y.2)
    · change radius x w + (C x u).2 = 0
      rw [h₂,neg_add_cancel]
  obtain ⟨hzu,hzero⟩ := hi _ _ _ hz
  have hw' : w = 0 := congrArg Prod.fst hzu
  exact ⟨h₁.symm.trans (by rw [hw',map_zero]),hzero⟩

include T in
theorem transverse (hf : IsSmoothEmbedding (𝓡 m) (𝓡 5) ∞ f)
    (hdim : m ≤ 2 := by decide) : Nonempty (Transverse f) := by
  have hd : Module.finrank ℝ (E (5+k) × ℝ) = Module.finrank ℝ (E (m+1) × E k) + (5-m) := by
    simp only [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  obtain ⟨C,hC,hi⟩ := complete_frame hd (T.inclusion_smooth hf.contMDiff) (T.inclusion_inj hf) hdim
  exact ⟨⟨T.project C,fun _ _ hx => T.project_smooth hC hx,T.project_independent hi⟩⟩

end Stable


/-- Stable triviality along a smoothly embedded sphere suffices to
construct a product tube in any open neighborhood of it. -/
theorem tube_of_stable [IsManifold (𝓡 5) ∞ Y] [T2Space Y]
    (hf : IsSmoothEmbedding (𝓡 m) (𝓡 5) ∞ f) (T : Stable (𝓡 m) f k)
    {U : Set Y} (ho : IsOpen U) (hu : ∀ x, f x ∈ U)
    (hdim : m ≤ 2 := by decide) :
    ∃ g : Domain m → Y, IsSmoothEmbedding (model m) (𝓡 5) ∞ g ∧
      (∀ x, g (x,0) = f x) ∧ ∀ z, g z ∈ U := by
  obtain ⟨B⟩ := T.transverse hf hdim
  exact product_tube hf B ho hu (by omega)

/-- A product neighborhood of a framed circle, with arbitrary open
control on the tube's image. -/
theorem circle_tube_of_stable [IsManifold (𝓡 5) ∞ Y] [T2Space Y]
    {f : Sphere 1 → Y} (hf : IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ f) (T : Stable (𝓡 1) f k)
    {U : Set Y} (ho : IsOpen U) (hu : ∀ x, f x ∈ U) :
    ∃ g : Sphere 1 × E 4 → Y, IsSmoothEmbedding ((𝓡 1).prod (𝓡 4)) (𝓡 5) ∞ g ∧
      (∀ x, g (x,0) = f x) ∧ ∀ z, g z ∈ U :=
  tube_of_stable hf T ho hu

section Filling

open Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X}

/-- Only the spheres that become null under the marking need to have
stably trivial ambient tangent bundle along them. -/
theorem framable_of_marked_stable (F : V.Filling L)
    (h : ∀ s : F.Embedded, (∃ y, ContinuousMap.Homotopic
      (V.mark.comp (F.inclusion.comp s.map)) (ContinuousMap.const (Sphere 2) y)) →
      ∃ k, Nonempty (Stable (𝓡 2) (sphereMap s) k)) : F.Framable := by
  let _ : IsManifold (𝓡 5) ∞ V.Y := V.smooth
  intro s hs
  obtain ⟨k,⟨T⟩⟩ := h s hs
  obtain ⟨B⟩ := T.transverse s.smooth
  exact tube s B

theorem framable_of_stable (F : V.Filling L)
    (h : ∀ s : F.Embedded, ∃ k, Nonempty (Stable (𝓡 2) (sphereMap s) k)) : F.Framable :=
  framable_of_marked_stable F (fun s _ => h s)

theorem framable_of_global (F : V.Filling L)
    (T : Stable (𝓡 5) (id : V.Y → V.Y) k) : F.Framable :=
  framable_of_stable F (fun s => ⟨k,⟨T.comp (g := sphereMap s) s.smooth.contMDiff⟩⟩)


/-- Stable framing on the interior suffices. No trivialization along
the collars or outside the compact region is used. -/
theorem framable_of_open (F : V.Filling L) (U : TopologicalSpace.Opens V.Y)
    (hU : interior V.region ⊆ U) (T : Stable (𝓡 5) (Subtype.val : U → V.Y) k) :
    F.Framable := by
  let _ : IsManifold (𝓡 5) ∞ V.Y := V.smooth
  apply framable_of_stable
  intro s
  let g : S → U := fun x => ⟨sphereMap s x,hU (s.inside x)⟩
  have hg : ContMDiff (𝓡 2) (𝓡 5) ∞ g := by
    intro x
    apply (ContMDiffAt.iff_comp_isImmersionAt (φ := (Subtype.val : U → V.Y))
      (IsImmersionAt.of_opens U (hU (s.inside x)))).mpr
    exact ⟨(s.smooth.contMDiff.continuous.subtype_mk _).continuousAt,s.smooth.contMDiff x⟩
  exact ⟨k,⟨T.comp hg⟩⟩

end Filling

end TwoLink.External.FrameTube
