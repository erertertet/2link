module

public import TwoLink.External.MorseParameter
public import TwoLink.Reduction

/-!
# Critical n points n in manifold charts

Criticality is defined intrinsically. A nondegenerate critical point
has an invertible Hessian in a chart n through the point. This suffices
both for isolation and for construction of a Morse coordinate chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

abbrev Dual (n : ℕ) := E n →L[ℝ] ℝ

lemma dim_dual (n : ℕ) : Module.finrank ℝ (E n) = Module.finrank ℝ (Dual n) := by
  have e : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Dual n := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap,Module.finrank_self,mul_one]

variable (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]

abbrev Smooth (f : X → ℝ) := ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f

abbrev chart (p : X) := chartAt (E n) p

def gradient (f : X → ℝ) (p : X) : E n → Dual n :=
  fderiv ℝ (f ∘ (chart n p).symm)

def Critical (f : X → ℝ) (x : X) : Prop := mvfderiv (𝓡 n) f x = 0

def Nondegenerate (f : X → ℝ) (x : X) : Prop :=
  ∃ p, x ∈ (chart n p).source ∧ Surjective (fderiv ℝ (gradient n f p) (chart n p x))

def points (f : X → ℝ) (K : Set X) : Set X := {x ∈ K | Critical n f x}

def MorseOn (f : X → ℝ) (K : Set X) : Prop :=
  ∀ x ∈ points n f K, Nondegenerate n f x

variable {n} [IsManifold (𝓡 n) ∞ X] {f g : X → ℝ} {x p : X} {z : E n} {K : Set X}

lemma local_smooth (hf : Smooth n f) (hz : z ∈ (chart n p).target) :
    ContDiffAt ℝ ∞ (f ∘ (chart n p).symm) z :=
  contMDiffAt_iff_contDiffAt.mp <| (hf _).comp z
    (contMDiffOn_chart_symm.contMDiffAt ((chart n p).open_target.mem_nhds hz))

lemma gradient_smooth (hf : Smooth n f) (hz : z ∈ (chart n p).target) :
    ContDiffAt ℝ ∞ (gradient n f p) z :=
  (local_smooth hf hz).fderiv_right (by simp)

lemma critical_local (hf : Smooth n f) (hz : z ∈ (chart n p).target) :
    Critical n f ((chart n p).symm z) ↔ gradient n f p z = 0 := by
  have hc := (mdifferentiable_chart (I := 𝓡 n) p).symm
  have he := mvfderiv_comp z ((hf _).mdifferentiableAt (by simp)) (hc.mdifferentiableAt hz)
  rw [mvfderiv_eq_fderiv] at he
  constructor
  · intro h
    rw [show mvfderiv (𝓡 n) f _ = 0 from h,ContinuousLinearMap.zero_comp] at he
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective v
    exact DFunLike.congr_fun he u
  intro h
  rw [show fderiv ℝ (f ∘ (chart n p).symm) z = 0 from h,ContinuousLinearMap.zero_comp] at he
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (hc.mfderiv_bijective hz).2 v
  exact DFunLike.congr_fun he.symm u

lemma critical_iff (hf : Smooth n f) (hx : x ∈ (chart n p).source) :
    Critical n f x ↔ gradient n f p (chart n p x) = 0 := by
  rw [← critical_local hf ((chart n p).map_source hx),(chart n p).left_inv hx]

lemma critical_closed (hf : Smooth n f) : IsClosed {x | Critical n f x} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hs := mem_chart_source (E n) x
  have hn : gradient n f x (chart n x x) ≠ 0 := fun h => hx ((critical_iff hf hs).mpr h)
  have ht := ((gradient_smooth hf ((chart n x).map_source hs)).continuousAt.comp
    ((chart n x).continuousAt hs)).eventually (isOpen_ne_fun continuous_id continuous_const
      |>.eventually_mem hn)
  filter_upwards [(chart n x).open_source.mem_nhds hs,ht] with y hy hu
  exact fun h => hu ((critical_iff hf hy).mp h)

lemma Nondegenerate.isolated (hn : Nondegenerate n f x) (hf : Smooth n f)
    (hc : Critical n f x) : ∀ᶠ y in 𝓝 x, Critical n f y → y = x := by
  obtain ⟨p,hx,h⟩ := hn
  have hs : ContDiffOn ℝ ∞ (gradient n f p) (chart n p).target :=
    fun _ hz => (gradient_smooth hf hz).contDiffWithinAt
  obtain ⟨e,he,hu,_⟩ := Sard.inverse_chart (chart n p).open_target hs
    ((chart n p).map_source hx) (Sard.invertible_of_surjective (dim_dual n) h)
  filter_upwards [(chart n p).open_source.mem_nhds hx, ((chart n p).continuousAt hx).preimage_mem_nhds
     (e.open_source.mem_nhds hu)] with y hy h'
  intro hcy
  apply (chart n p).injOn hy hx
  apply e.injOn h' hu
  rw [he,(critical_iff hf hy).mp hcy,(critical_iff hf hx).mp hc]

lemma MorseOn.finite (h : MorseOn n f K) (hf : Smooth n f) (hk : IsCompact K) :
    (points n f K).Finite := by
  have hs : IsCompact (points n f K) := hk.inter_right (critical_closed hf)
  apply hs.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp ((h x hx).isolated hf hx.2)
  refine ⟨V,ho,?_⟩
  ext y
  exact ⟨fun h' => hv h'.1 h'.2.2,by rintro rfl; exact ⟨hm,hx⟩⟩

variable {c : ℝ}

omit [IsManifold (𝓡 n) ∞ X] in
lemma gradient_congr (hx : x ∈ (chart n p).source) (h : ∀ᶠ y in 𝓝 x, g y = f y + c) :
    gradient n g p =ᶠ[𝓝 (chart n p x)] gradient n f p := by
  have ht : Tendsto (chart n p).symm (𝓝 (chart n p x)) (𝓝 x) := by
    simpa only [(chart n p).left_inv hx] using
      ((chart n p).symm.continuousAt ((chart n p).map_source hx)).tendsto
  have he : g ∘ (chart n p).symm =ᶠ[𝓝 (chart n p x)]
      fun z => (f ∘ (chart n p).symm) z + c := ht.eventually h
  exact (he.fderiv (𝕜 := ℝ)).trans (Eventually.of_forall fun _ => fderiv_add_const c)

lemma critical_congr (hf : Smooth n f) (hg : Smooth n g)
    (h : ∀ᶠ y in 𝓝 x, g y = f y + c) : Critical n g x ↔ Critical n f x := by
  have hx := mem_chart_source (E n) x
  rw [critical_iff hf hx,critical_iff hg hx,(gradient_congr hx h).self_of_nhds]

omit [IsManifold (𝓡 n) ∞ X] in
lemma Nondegenerate.congr (hn : Nondegenerate n f x)
    (h : ∀ᶠ y in 𝓝 x, g y = f y + c) : Nondegenerate n g x := by
  obtain ⟨p,hx,he⟩ := hn
  refine ⟨p,hx,?_⟩
  rwa [(gradient_congr hx h).fderiv_eq]

end TwoLink.External.Morse
