module

public import TwoLink.External.SardRegular
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Sard's theorem for a manifold source

Pass to a countable family of charts of a second-countable smooth
manifold. The target may be any finite-dimensional real normed space.
The same chart argument gives discreteness of regular fibers in
equal dimensions.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology Manifold
open Function Set Filter Metric MeasureTheory Manifold

variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    {f : M → F} {U : Set M} {y : F}

def MRegular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → F) (U : Set M) (y : F) : Prop :=
  ∀ x ∈ U, f x = y → Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)

def domain (E : Type) [NormedAddCommGroup E] [ChartedSpace E M] (U : Set M) (p : M) :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U

omit [NormedSpace ℝ E] in
lemma domain_open (ho : IsOpen U) (p : M) : IsOpen (domain E U p) :=
  (chartAt E p).symm.isOpen_inter_preimage ho

variable [IsManifold 𝓘(ℝ,E) ∞ M]

lemma chart_smooth (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt E p).symm) (domain E U p) :=
  contMDiffOn_iff_contDiffOn.mp
    (hf.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right)

lemma chart_regular_iff (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U)
    (p : M) {z : E} (hz : z ∈ domain E U p) :
    Surjective (fderiv ℝ (f ∘ (chartAt E p).symm) z) ↔
      Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f ((chartAt E p).symm z)) := by
  have hd := (mdifferentiable_chart (I := 𝓘(ℝ,E)) p).symm
  have h := (hf.contMDiffAt (ho.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have he := mfderiv_comp z h (hd.mdifferentiableAt hz.1)
  rw [mfderiv_eq_fderiv] at he
  let S := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let T := NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ (chartAt E p).symm) z)
  constructor
  · intro hs v
    obtain ⟨w,hw⟩ := hs (T v)
    refine ⟨mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z (S.symm w),?_⟩
    have ha := (DFunLike.congr_fun he (S.symm w)).symm
    apply ha.trans
    change T.symm (fderiv ℝ _ z (S (S.symm w))) = v
    rw [S.apply_symm_apply,hw,T.symm_apply_apply]
  · intro hs v
    obtain ⟨w,hw⟩ := hs (T.symm v)
    obtain ⟨a,ha⟩ := hd.mfderiv_surjective hz.1 w
    refine ⟨S a,T.symm.injective ?_⟩
    apply (DFunLike.congr_fun he a).trans
    rw [ContinuousLinearMap.comp_apply,ha,hw]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

section

variable [SecondCountableTopology M]

theorem critical_values_null_manifold [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) :
    μ (f '' {x ∈ U | ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)}) = 0 := by
  let s := {x ∈ U | ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)}
  let V (x : M) := s ∩ (chartAt E x).source
  have hn (x : M) (_hx : x ∈ s) : V x ∈ 𝓝[s] x :=
    inter_mem_nhdsWithin s ((chartAt E x).open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨T,ht,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  refine measure_mono_null (image_mono hs) ?_
  rw [image_iUnion₂]
  refine (measure_biUnion_null_iff hc).mpr fun p _ => ?_
  refine measure_mono_null ?_ (critical_values_null μ (domain_open ho p) (chart_smooth hf p))
  rintro _ ⟨x,⟨⟨hx,hd⟩,hx'⟩,rfl⟩
  let c := chartAt E p
  have hz : c x ∈ domain E U p := ⟨c.map_source hx',by rwa [mem_preimage,c.left_inv hx']⟩
  refine ⟨c x,⟨hz,?_⟩,congrArg f (c.left_inv hx')⟩
  intro h
  have hs := (chart_regular_iff ho hf p hz).mp h
  rw [show (chartAt E p).symm (c x) = x from c.left_inv hx'] at hs
  exact hd hs

theorem ae_mregular [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) :
    ∀ᵐ y ∂μ, MRegular E f U y := by
  rw [ae_iff]
  refine measure_mono_null ?_ (critical_values_null_manifold μ ho hf)
  intro y hy
  change ¬ MRegular E f U y at hy
  unfold MRegular at hy
  push Not at hy
  obtain ⟨x,hx,he,hs⟩ := hy
  exact ⟨x,⟨hx,hs⟩,he⟩

theorem dense_mregular (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) :
    Dense {y | MRegular E f U y} := by
  let _ := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact dense_of_ae (ae_mregular Measure.addHaar ho hf)

end

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem MRegular.chart (h : MRegular E f U y) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (p : M) :
    Regular (f ∘ (chartAt E p).symm) (domain E U p) y :=
  fun _ hz he => (chart_regular_iff ho hf p hz).mpr (h _ hz.2 he)

theorem MRegular.discrete (h : MRegular E f U y) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) :
    IsDiscrete {x ∈ U | f x = y} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hx,rfl⟩
  let c := chartAt E x
  have hs : x ∈ c.source := mem_chart_source _ _
  have hv : c x ∈ domain E U x := ⟨c.map_source hs,by rwa [mem_preimage,c.left_inv hs]⟩
  have hc := (h.chart ho hf x).discrete hd (domain_open ho x) (chart_smooth hf x)
  obtain ⟨V,ho',he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hc (c x)
    ⟨hv,congrArg f (c.left_inv hs)⟩
  refine ⟨_,c.isOpen_inter_preimage ho',?_⟩
  ext z
  constructor
  · rintro ⟨⟨hz,hv'⟩,hu,hy⟩
    apply c.injOn hz hs
    have hcz : c z ∈ domain E U x := ⟨c.map_source hz,by rwa [mem_preimage,c.left_inv hz]⟩
    exact mem_singleton_iff.mp (he ▸ (show c z ∈ V ∩
      {a ∈ domain E U x | (f ∘ c.symm) a = f x} from
      ⟨hv',hcz,(congrArg f (c.left_inv hz)).trans hy⟩))
  · intro hzx
    have : z = x := hzx
    subst z
    have hm := he.symm ▸ (mem_singleton (c x))
    exact ⟨⟨hs,hm.1⟩,hx,rfl⟩

theorem MRegular.finite (h : MRegular E f U y) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U)
    {K : Set M} (hk : IsCompact K) (hu : K ⊆ U) :
    {x ∈ K | f x = y}.Finite :=
  (compact_level hk (hf.continuousOn.mono hu) y).finite <|
    (h.discrete hd ho hf).mono (fun _ hz => ⟨hu hz.1,hz.2⟩)

end TwoLink.External.Sard
