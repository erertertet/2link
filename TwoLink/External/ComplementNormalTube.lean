module

public import TwoLink.External.ComplementFacts
public import TwoLink.External.ComplementLocal

/-!
# A normal disk bundle for the original smooth link

Choose a point outside the link and use a single stereographic chart into
Euclidean four-space. The normal planes are perpendicular to the image of
the manifold derivative. The chain rule identifies them with the planes
used in each Euclidean parametrization. The resulting normal bundle is
embedded over the entire labelled link at once.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace Stereographic

variable {m : ℕ} {L : TwoLink m} (a : L.Complement)

def proj : OpenPartialHomeomorph (Sphere 4) (E 4) := chartAt (E 4) (-a.val)

theorem proj_source : (proj a).source = {a.val}ᶜ := by
  let : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 4 (- -a.val)).source = _
  rw [stereographic'_source,neg_neg]

theorem proj_target : (proj a).target = Set.univ := by
  let : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (- -a.val)

theorem link_mem (p : Fin m × Sphere 2) : linkMap L p ∈ (proj a).source := by
  rw [proj_source]
  intro h
  have he : linkMap L p = a.val := h
  apply a.property
  exact Set.mem_iUnion.mpr ⟨p.1,p.2,he⟩

def position (p : Fin m × Sphere 2) : E 4 := proj a (linkMap L p)

theorem position_cont : Continuous (position a) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ((proj a).continuousAt (link_mem a p)).comp
    (linkMap_closedEmbedding L).continuous.continuousAt

theorem position_inj : Function.Injective (position a) := by
  intro p q h
  exact (linkMap_closedEmbedding L).injective
    ((proj a).injOn (link_mem a p) (link_mem a q) h)

def component (i : Fin m) : Sphere 2 → E 4 := proj a ∘ L.component i

theorem smooth (i : Fin m) (x : Sphere 2) :
    ContMDiffAt (𝓡 2) (𝓡 4) 2 (component a i) x := by
  have hc : ContMDiffAt (𝓡 4) (𝓡 4) 2 (proj a) (L.component i x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-a.val))
      (link_mem a (i,x))
  exact hc.comp x (f := L.component i) ((L.smoothEmbedding i).contMDiff.of_le (by simp) x)

theorem inj (i : Fin m) (x : Sphere 2) :
    Function.Injective (mvfderiv (𝓡 2) (component a i) x) := by
  have hc : OpenPartialHomeomorph.MDifferentiable (𝓡 4) (𝓡 4) (proj a) :=
    mdifferentiable_chart _
  have hu : L.component i x ∈ (proj a).source := link_mem a (i,x)
  have hf := (L.smoothEmbedding i).contMDiff x
  have he := ((L.smoothEmbedding i).isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  have hm : Function.Injective (mfderiv (𝓡 2) (𝓡 4) (component a i) x) := by
    rw [component,mfderiv_comp x (hc.mdifferentiableAt hu) (hf.mdifferentiableAt (by simp))]
    exact (hc.mfderiv_injective hu).comp he
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective.comp hm

def plane (p : Fin m × Sphere 2) : Submodule ℝ (E 4) :=
  (LinearMap.range (mvfderiv (𝓡 2) (component a p.1) p.2).toLinearMap)ᗮ

theorem local_calculus (i : Fin m) (x : Sphere 2) (y : E 2)
    (hy : y ∈ (chartAt (E 2) x).target) :
    let c := (chartAt (E 2) x).symm
    let g := component a i ∘ c
    ContDiffAt ℝ 2 g y ∧ Function.Injective (fderiv ℝ g y) ∧
      plane a (i,c y) = (LinearMap.range (fderiv ℝ g y).toLinearMap)ᗮ := by
  let c := (chartAt (E 2) x).symm
  let g := component a i ∘ c
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) 2 c y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy
  have hd : OpenPartialHomeomorph.MDifferentiable (𝓡 2) (𝓡 2) c :=
    (mdifferentiable_chart x).symm
  have hb := hd.mfderiv_bijective hy
  have he := mvfderiv_comp y (f := (c : E 2 → Sphere 2))
    ((smooth a i (c y)).mdifferentiableAt (by norm_num)) (hc.mdifferentiableAt (by norm_num))
  rw [mvfderiv_eq_fderiv] at he
  let D := mvfderiv (𝓡 2) (component a i) (c y)
  let R := (mfderiv (𝓡 2) (𝓡 2) c y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  have hr : Function.Bijective R := hb.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.bijective
  have eq : fderiv ℝ g y = D.comp R := by
    apply ContinuousLinearMap.ext
    intro v
    have hh := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh
  refine ⟨contMDiffAt_iff_contDiffAt.mp ((smooth a i (c y)).comp y (f := c) hc), ?_, ?_⟩
  · rw [eq]
    exact (inj a i (c y)).comp hr.1
  · rw [eq]
    have h : LinearMap.range (D.comp R).toLinearMap = LinearMap.range D.toLinearMap := by
      ext z
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨R v,rfl⟩
      · rintro ⟨v,rfl⟩
        obtain ⟨u,rfl⟩ := hr.2 v
        exact ⟨u,rfl⟩
    rw [h]
    rfl

theorem label_embedding (i : Fin m) :
    Topology.IsOpenEmbedding (fun x : Sphere 2 => (i,x)) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_const.prodMk continuous_id) (fun _ _ h => congrArg Prod.snd h)
  intro U hu
  change IsOpen ((fun x : Sphere 2 => (i,x)) '' U)
  rw [show (fun x : Sphere 2 => (i,x)) '' U = ({i} : Set (Fin m)) ×ˢ U by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨rfl,hx⟩
    · rintro ⟨hi,hp⟩
      exact ⟨p.2,hp,Prod.ext (Set.eq_of_mem_singleton hi).symm rfl⟩]
  exact (isOpen_discrete _).prod hu

/-- Local parametrizations for the disjoint union, using a discrete
coordinate for the component label. -/
theorem link_charts (p : Fin m × Sphere 2) :
    ∃ e : OpenPartialHomeomorph (Fin m × Sphere 2) (E 2), p ∈ e.source ∧
      ∀ y ∈ e.target, ContDiffAt ℝ 2 (position a ∘ e.symm) y ∧
      Function.Injective (fderiv ℝ (position a ∘ e.symm) y) ∧
      plane a (e.symm y) =
        (LinearMap.range (fderiv ℝ (position a ∘ e.symm) y).toLinearMap)ᗮ := by
  obtain ⟨i,x⟩ := p
  let : Nonempty (Sphere 2) := ⟨x⟩
  let b := (label_embedding i).toOpenPartialHomeomorph _
  let c := chartAt (E 2) x
  refine ⟨b.symm.trans c,?_,?_⟩
  · have hx : x ∈ b.source := by simp [b]
    change b x ∈ (b.symm.trans c).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨b.map_source hx, by
      rw [Set.mem_preimage,b.left_inv hx]
      exact mem_chart_source _ _⟩
  · intro y hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact local_calculus a i x y hy.1

theorem inverse_open : Topology.IsOpenEmbedding (proj a).symm := by
  have hs : (proj a).symm.source = Set.univ := proj_target a
  have hc := (proj a).symm.continuousOn
  rw [hs,continuousOn_univ] at hc
  have hi := (proj a).symm.injOn
  rw [hs,Set.injOn_univ] at hi
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun U hu =>
    (proj a).symm.isOpen_image_of_subset_source hu (hs.symm ▸ Set.subset_univ U)

include a in
theorem normalTube_of_point : Nonempty (NormalTube L) := by
  let : MetricSpace (Fin m) := TopologicalSpace.metrizableSpaceMetric _
  have hreg : ∀ p, TubeRadius.Regular (plane a) (position a) p := link_charts a
  obtain ⟨g,hg,h₀⟩ := TubeRadius.regular_global (plane a) (position a)
    (position_cont a) (position_inj a) hreg
  refine ⟨{
    plane := plane a
    localFrame := fun x => (TubeRadius.regular_patch _ _ (hreg x)).1
    chart := (proj a).symm ∘ g
    isOpenEmbedding := (inverse_open a).comp hg
    zero := ?_ }⟩
  intro i x
  change (proj a).symm (g (TubeRadius.zeroSection (plane a) (i,x))) = _
  rw [h₀]
  exact (proj a).left_inv (link_mem a (i,x))

end Stereographic

/-- Every smooth link in the range of the slicing problem has an embedded
normal plane bundle. No trivialization or orientation is chosen here. -/
theorem normalTube {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : Nonempty (NormalTube L) := by
  obtain ⟨a⟩ := complement_nonempty hm L
  exact Stereographic.normalTube_of_point a

end TwoLink.External
